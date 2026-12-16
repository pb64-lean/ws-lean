module

import HaclStar.Random
import Std.Data.HashMap
public import Std.Async.Timer
public import Std.Sync.Channel
public import Std.Sync.Mutex
public import Ws.Internal.Async
public import Ws.Message
public import Ws.PerMessageDeflate.Session
public import Ws.Transport.ByteStream

public section

namespace Ws

open Std.Async
open Ws.Internal (asyncTaskSelector)

namespace Connection

inductive SendErrorKind where
  | closed
  | invalidArgument
  | protocol
  | compression
  | transport
  | timeout
  | cancelled
  deriving Inhabited, Repr, BEq, DecidableEq

structure SendError where
  kind : SendErrorKind
  message : String
  deriving Inhabited, Repr, BEq, DecidableEq

inductive ReceiveErrorKind where
  | protocol
  | compression
  | transport
  | backpressure
  | timeout
  | cancelled
  deriving Inhabited, Repr, BEq, DecidableEq

structure ReceiveError where
  kind : ReceiveErrorKind
  message : String
  closeCode? : Option CloseCode := none
  deriving Inhabited, Repr, DecidableEq

inductive TerminationKind where
  | clean
  | endOfStream
  | protocolError
  | transportError
  | timeout
  | aborted
  deriving Inhabited, Repr, BEq, DecidableEq

structure Termination where
  kind : TerminationKind
  localClose? : Option Message.Close := none
  peerClose? : Option Message.Close := none
  detail? : Option String := none
  deriving Inhabited

structure Config where
  limits : Limits := {}
  fragmentSize : Nat := 64 * 1024
  incomingCapacity : Nat := 64
  compressionThreshold : Nat := 1024
  compressByDefault : Bool := true
  closeTimeoutMs : Nat := 5000
  retireTimeoutMs : Nat := 200
  deriving Inhabited, Repr

structure SendOptions where
  compress? : Option Bool := none
  deriving Inhabited, Repr, BEq, DecidableEq

private inductive Phase where
  | open
  | closeQueued
  | closeSent
  | terminal
  deriving Inhabited, BEq

private abbrev SendResult := Except SendError Unit

private structure State where
  phase : Phase := .open
  localClose? : Option Message.Close := none
  peerClose? : Option Message.Close := none
  abortRequested : Bool := false
  protocolHandoff? : Option (AsyncTask Bool) := none
  closeTimedOut : Bool := false
  terminalReceiveError? : Option ReceiveError := none
  /-- Signals convey readiness only. Cancellation never consumes an event or permit. -/
  receiveWaiters : Std.HashMap Nat (IO.Promise Unit) := {}
  sendWaiters : Std.HashMap Nat (IO.Promise Unit) := {}
  controlWaiters : Std.HashMap Nat (IO.Promise Unit) := {}
  /-- Only admitted writes register. Termination takes the remaining
  completion promises under the phase-transition lock. -/
  nextWriteId : Nat := 0
  pendingWrites : Array (Nat × IO.Promise SendResult) := #[]

private inductive WriteOperation where
  | message (message : Message.Message) (compress : Bool)
  | textFrames (wire : ByteArray)
  | ping (payload : ByteArray)
  | pong (payload : ByteArray)
  | automaticPong (payload : ByteArray)
  | close (value : Message.Close)

private structure WriteRequest where
  operation : WriteOperation
  completion : IO.Promise (Except SendError Unit)

private inductive NextWrite where
  | data (request? : Option WriteRequest)
  | control (request? : Option WriteRequest)

private structure Runtime where
  role : Role
  stream : Transport.ByteStream
  config : Config
  compression? : Option PerMessageDeflate.Session
  state : Std.Mutex State
  admission : Std.CloseableChannel Unit
  outbound : Std.CloseableChannel WriteRequest
  controlAdmission : Std.CloseableChannel Unit
  control : Std.CloseableChannel WriteRequest
  closeStarted : IO.Promise Unit
  closeFinished : IO.Promise Unit
  closeWritten : IO.Promise (Except SendError Unit)
  abortStarted : IO.Promise Unit
  terminal : IO.Promise Termination
  incoming : Std.CloseableChannel Message.Event
  selection : Async NextWrite

private inductive ReaderResult where
  | clean
  | endOfStream
  | failed (error : ReceiveError)
  | aborted

private inductive WriterResult where
  | stopped
  | failed (error : SendError)
  | aborted

structure Connection where
  private runtime : Runtime
  private deadline : AsyncTask Unit
  private abortSignal : AsyncTask Unit
  private reader : AsyncTask ReaderResult
  private writer : AsyncTask WriterResult
  private owner : AsyncTask Termination

def role (connection : Connection) : Role := connection.runtime.role

def version (connection : Connection) : Transport.Version :=
  connection.runtime.stream.version

private def sendErrorOfProtocol (error : Error) : SendError :=
  { kind := if error.kind == .invalidArgument then .invalidArgument else .protocol,
    message := error.message }

private def receiveErrorOfProtocol (error : Error) : ReceiveError :=
  { kind := .protocol, message := error.message, closeCode? := error.closeCode? }

private def receiveErrorOfCompression (error : PerMessageDeflate.Raw.Error) : ReceiveError :=
  match error with
  | .outputLimit =>
      { kind := .compression, message := toString error,
        closeCode? := some .messageTooBig }
  | .corruptData =>
      { kind := .compression, message := toString error,
        closeCode? := some .protocolError }
  | .invalidWindow | .outOfMemory | .closed | .backend =>
      { kind := ReceiveErrorKind.compression
        message := toString error
        closeCode? := some CloseCode.internalError }

private def sendErrorOfCompression (error : PerMessageDeflate.Raw.Error) : SendError :=
  { kind := .compression, message := toString error }

private def sendErrorOfTransport (error : Transport.Failure) : SendError :=
  { kind := .transport, message := error.message }

private def receiveErrorOfTransport (error : Transport.Failure) : ReceiveError :=
  { kind := if error.kind == .cancelled then .cancelled else .transport,
    message := error.message }

private def closeChannel (channel : Std.CloseableChannel α) : BaseIO Unit := do
  discard <| channel.close.toBaseIO

private def notifyAdmission (runtime : Runtime) (control : Bool) : BaseIO Unit := do
  let waiters ← runtime.state.atomically do
    let state ← get
    if control then
      unless state.controlWaiters.isEmpty do set { state with controlWaiters := {} }
      pure state.controlWaiters
    else
      unless state.sendWaiters.isEmpty do set { state with sendWaiters := {} }
      pure state.sendWaiters
  if waiters.isEmpty then return
  for (_, ready) in waiters do ready.resolve ()

private def notifySenders (runtime : Runtime) : BaseIO Unit := do
  notifyAdmission runtime false
  notifyAdmission runtime true

private def closeWriterChannels (runtime : Runtime) : BaseIO Unit := do
  closeChannel runtime.outbound
  closeChannel runtime.admission
  closeChannel runtime.control
  closeChannel runtime.controlAdmission
  notifySenders runtime

private def releaseAdmission (runtime : Runtime) (control : Bool := false) : BaseIO Unit := do
  let channel := if control then runtime.controlAdmission else runtime.admission
  if ← channel.trySend () then notifyAdmission runtime control

private def submissionCancelled
    (cancellation? : Option Std.CancellationToken) : BaseIO Bool := do
  if ← IO.checkCanceled then return true
  if let some cancellation := cancellation? then
    if ← cancellation.isCancelled then return true
  pure false

/-- Read the raw cancellation flag only while task completion is excluded.
Lean's IO.cancel sets this flag but does not notify a suspended task. -/
@[extern "ws_pending_task_cancelled"]
private opaque pendingTaskCancelled (task : @& AsyncTask α) : BaseIO Bool

private structure CancellationWatcher where
  stop : Std.CancellationToken
  done : AsyncTask Unit

private structure PendingCancellations where
  nextId : Nat := 0
  watcher? : Option CancellationWatcher := none
  active : Std.HashMap Nat (BaseIO Bool × Std.CancellationToken) := {}
  deriving Inhabited

private initialize pendingCancellations : Std.Mutex PendingCancellations ← Std.Mutex.new {}

/-- One lazy timer across all sends and receives bridges raw IO.cancel to a
token. It never probes a queue or wakes an uncancelled caller. The lock prevents
a registered task from returning while its flag is being read. -/
private def watchCancellations (stop : Std.CancellationToken) : Async Unit := do
  repeat
    -- Each selector unregisters the losing wait, including the timer on stop.
    Selectable.one #[.case (← Selector.sleep 32) pure, .case stop.selector pure]
    let stopped ← pendingCancellations.atomically do
      -- A tick can race the last removal and a new watcher's registration.
      if ← stop.isCancelled then return true
      for (_, (isCancelled, cancelled)) in (← get).active do
        if ← isCancelled then cancelled.cancel
      return false
    if stopped then return

private def unregisterCancellation (id : Nat) : Async Unit := do
  let done? ← pendingCancellations.atomically do
    let state ← get
    let active := state.active.erase id
    unless active.isEmpty do
      set { state with active }
      return none
    set { state with active := {}, watcher? := none }
    let some watcher := state.watcher? | return none
    watcher.stop.cancel
    return some watcher.done
  -- Join outside the lock so a racing tick can finish and new calls can register.
  if let some done := done? then Async.ofAsyncTask done

/-- Register the exact task returned by Async.toIO before it may run. The
registry retains a flag probe so different result types can share the timer. -/
private def withCancellationWatch [Nonempty α]
    (action : Nat → AsyncTask α → Std.CancellationToken → Async α) : Async α := do
  let cancelled ← Std.CancellationToken.new
  let started ← IO.Promise.new
  let task ← Async.toIO do
    let (id, task) ← Async.ofTask started.result!
    try
      action id task cancelled
    finally
      unregisterCancellation id
  let id ← pendingCancellations.atomically do
    let state ← get
    let watcher ← match state.watcher? with
      | some watcher => pure watcher
      | none => do
        let stop ← Std.CancellationToken.new
        pure { stop, done := ← EAsync.asTask (watchCancellations stop) }
    let id := state.nextId
    set { state with
      watcher? := some watcher, nextId := id + 1,
      active := state.active.insert id (pendingTaskCancelled task, cancelled) }
    return id
  started.resolve (id, task)
  Async.ofAsyncTask task

private def waitForNotification (ready : IO.Promise Unit)
    (cancelled : Std.CancellationToken) (cancellation? : Option Std.CancellationToken) :
    Async Unit := do
  let selectors := #[
    Selectable.case (asyncTaskSelector (AsyncTask.ofPurePromise ready)) pure,
    Selectable.case cancelled.selector pure]
  let selectors := match cancellation? with
    | some token => selectors.push (.case token.selector pure)
    | none => selectors
  Selectable.one selectors

private inductive AdmissionResult where
  | acquired
  | closed
  | cancelled
  | wait (ready : IO.Promise Unit)

/-- Probe and register under the lock used by notifyAdmission. A notification
never transfers a permit. Only a live caller can take one on its next probe. -/
private def tryAdmission (runtime : Runtime) (control : Bool) (id : Nat)
    (task : AsyncTask SendResult) (cancellation? : Option Std.CancellationToken) :
    BaseIO AdmissionResult :=
  runtime.state.atomically do
    if (← pendingTaskCancelled task) || (← submissionCancelled cancellation?) then
      return .cancelled
    let state ← get
    let channel := if control then runtime.controlAdmission else runtime.admission
    if state.abortRequested || state.phase != .open || (← channel.isClosed) then
      return .closed
    if (← channel.tryRecv).isSome then return .acquired
    let ready ← IO.Promise.new
    if control then
      set { state with controlWaiters := state.controlWaiters.insert id ready }
    else
      set { state with sendWaiters := state.sendWaiters.insert id ready }
    return .wait ready

private def terminalSendError (termination : Termination) : SendError :=
  match termination.kind with
  | .timeout => {
      kind := .timeout,
      message := termination.detail?.getD "WebSocket operation timed out" }
  | .aborted => {
      kind := .cancelled,
      message := termination.detail?.getD "WebSocket connection was aborted" }
  | _ => {
      kind := .closed,
      message := termination.detail?.getD "WebSocket connection is closed" }

/-- Read a settled task directly; pending tasks retain the normal async wait.
The readiness check is monotonic, so the get cannot block this worker. -/
private def awaitReady (task : Task α) : Async α := do
  if ← IO.hasFinished task then return task.get
  Async.ofAsyncTask (task.map (sync := true) Except.ok)

private def WriteOperation.isControl : WriteOperation → Bool
  | .message .. | .textFrames _ => false
  | _ => true

private def cancelledAdmission (control : Bool) : SendError :=
  { kind := .cancelled, message := if control then "WebSocket control admission was cancelled"
      else "WebSocket data admission was cancelled" }

/-- Cooperative cancellation stops at admission. Forced cancellation can also
stop the observer while the writer retains the request and its permit. -/
private def awaitCompletion (completion : IO.Promise SendResult)
    (observer? : Option (AsyncTask SendResult × Std.CancellationToken)) : Async SendResult := do
  let dropped : SendResult := .error {
    kind := .cancelled, message := "write completion was dropped" }
  let some (task, cancelled) := observer?
    | return (← awaitReady completion.result?).getD dropped
  let stopped : SendResult := .error {
    kind := .cancelled, message := "WebSocket write observation was cancelled" }
  let result ← Selectable.one #[
    .case (asyncTaskSelector (completion.result?.map (sync := true) Except.ok))
      (fun result => pure (result.getD dropped)),
    .case cancelled.selector (fun _ => pure stopped)]
  if ← pendingTaskCancelled task then return stopped
  return result

/-- The writer or the terminal owner resolves this exact promise. Enqueue and
register under the phase lock so no write can miss the terminal snapshot. -/
private def submitClaimed (runtime : Runtime) (operation : WriteOperation)
    (observer? : Option (AsyncTask SendResult × Std.CancellationToken) := none)
    (cancellation? : Option Std.CancellationToken := none) : Async SendResult := do
  let control := operation.isControl
  let completion ← IO.Promise.new
  let registered : Except SendError Nat ← runtime.state.atomically do
    let state ← get
    if let some (task, _) := observer? then
      if (← pendingTaskCancelled task) || (← submissionCancelled cancellation?) then
        return .error (cancelledAdmission control)
    unless operation matches .close _ | .automaticPong _ do
      if state.phase != .open || state.abortRequested then
        return .error { kind := .closed, message := "WebSocket close handshake has started" }
    let queue := if control then runtime.control else runtime.outbound
    if state.phase == .terminal || !(← queue.trySend { operation, completion }) then
      return .error { kind := .closed, message := "WebSocket writer is closed" }
    let id := state.nextWriteId
    set { state with
      nextWriteId := id + 1
      pendingWrites := state.pendingWrites.push (id, completion) }
    return .ok id
  match registered with
  | .error error =>
    unless operation matches .close _ do releaseAdmission runtime control
    pure (.error error)
  | .ok id =>
    try
      awaitCompletion completion observer?
    finally
      runtime.state.atomically do
        modify fun state => { state with
          pendingWrites := state.pendingWrites.filter (fun entry => entry.1 != id) }

private def submitOpen (runtime : Runtime) (operation : WriteOperation)
    (cancellation? : Option Std.CancellationToken := none) : Async SendResult := do
  let control := operation.isControl
  if ← submissionCancelled cancellation? then return .error (cancelledAdmission control)
  withCancellationWatch fun id task cancelled => do
    repeat
      match ← tryAdmission runtime control id task cancellation? with
      | .cancelled => return .error (cancelledAdmission control)
      | .closed => return .error { kind := .closed, message := "WebSocket connection is closed" }
      | .acquired => return ← submitClaimed runtime operation (some (task, cancelled)) cancellation?
      | .wait ready =>
        try
          waitForNotification ready cancelled cancellation?
        finally
          runtime.state.atomically do
            if control then
              modify fun state => { state with controlWaiters := state.controlWaiters.erase id }
            else
              modify fun state => { state with sendWaiters := state.sendWaiters.erase id }

private def signalCloseStarted (runtime : Runtime) : BaseIO Unit := do
  discard <| runtime.closeStarted.resolve ()
  notifySenders runtime

private def signalCloseWritten (runtime : Runtime) (result : Except SendError Unit) : BaseIO Unit := do
  discard <| runtime.closeWritten.resolve result

private def closeResult (runtime : Runtime) (result : Except SendError Unit) :
    BaseIO (Except SendError Unit) := do
  let timedOut ← runtime.state.atomically do pure (← get).closeTimedOut
  if timedOut then
    pure (.error { kind := .timeout, message := "WebSocket close handshake timed out" })
  else pure result

private inductive CloseSubmission where
  | send
  | awaitQueued
  | alreadySent

private def submitClose (runtime : Runtime) (value : Message.Close)
    (cancellation? : Option Std.CancellationToken := none) :
    Async (Except SendError Unit) := do
  if let some cancellation := cancellation? then
    if ← cancellation.isCancelled then
      return .error {
        kind := .cancelled, message := "WebSocket Close admission was cancelled" }
  let submission ← runtime.state.atomically do
    let state ← get
    if state.phase == .open then
      set { state with phase := .closeQueued, localClose? := some value }
      pure CloseSubmission.send
    else if state.phase == .closeQueued then
      pure CloseSubmission.awaitQueued
    else pure CloseSubmission.alreadySent
  match submission with
  | .alreadySent => pure (.ok ())
  | .awaitQueued =>
      match ← Async.ofTask runtime.closeWritten.result? with
      | some result => closeResult runtime result
      | none => pure (.error {
          kind := .cancelled, message := "queued Close completion was dropped" })
  | .send =>
    signalCloseStarted runtime
    closeResult runtime (← submitClaimed runtime (.close value))

private def submitForcedClose (runtime : Runtime) (value : Message.Close) :
    Async (Except SendError Unit) := do
  closeResult runtime (← submitClaimed runtime (.close value))

private def randomMaskKey : IO (Except SendError UInt32) := do
  try
    let bytes ← HaclStar.Random.bytes 4
    pure <| .ok (bytes[0]!.toUInt32 <<< 24 ||| bytes[1]!.toUInt32 <<< 16 |||
      bytes[2]!.toUInt32 <<< 8 ||| bytes[3]!.toUInt32)
  catch error =>
    pure (.error { kind := .transport, message := s!"WebSocket masking key: {error}" })

private def sendFrame (runtime : Runtime) (frame : Frame.Frame) :
    Async (Except SendError Unit) := do
  let maskKey? ← if runtime.role.masksOutbound then
      match ← randomMaskKey with
      | .ok key => pure (some key)
      | .error error => return .error error
    else pure none
  let encoded ← match Frame.encode runtime.role maskKey? frame with
    | .ok bytes => pure bytes
    | .error error => return .error (sendErrorOfProtocol error)
  match ← runtime.stream.send encoded with
  | .ok _ => pure (.ok ())
  | .error error => pure (.error (sendErrorOfTransport error))

private def resolveWrite (request : WriteRequest) (result : Except SendError Unit) :
    BaseIO Unit := do
  discard <| request.completion.resolve result

private def executeControlWrite (runtime : Runtime) (operation : WriteOperation) :
    Async (Except SendError Unit) :=
  match operation with
  | .ping payload => sendFrame runtime { opcode := .ping, payload }
  | .pong payload => sendFrame runtime { opcode := .pong, payload }
  | .automaticPong payload => sendFrame runtime { opcode := .pong, payload }
  | .close value =>
      match Message.Close.payload runtime.role value with
      | .error error => pure (.error (sendErrorOfProtocol error))
      | .ok payload => sendFrame runtime { opcode := .close, payload }
  | .message .. | .textFrames _ => pure (.error {
      kind := .protocol, message := "data request appeared on the control queue" })

private def markCloseSent (runtime : Runtime) : BaseIO Unit :=
  runtime.state.atomically do
    modify fun state => { state with phase := .closeSent }

private def bestEffortInternalClose (runtime : Runtime) : Async Unit := do
  let value := (Message.Close.create runtime.role (some CloseCode.internalError) "").toOption
  let some value := value | pure ()
  let shouldSend ← runtime.state.atomically do
    let state ← get
    if state.phase == .open then
      set { state with phase := .closeQueued, localClose? := some value }
      pure true
    else pure false
  if shouldSend then
    signalCloseStarted runtime
    if let .ok payload := Message.Close.payload runtime.role value then
      match ← sendFrame runtime { opcode := .close, payload } with
      | .ok _ => markCloseSent runtime
      | .error _ => pure ()

private partial def servicePendingControls (runtime : Runtime) :
    Async (Except SendError Bool) := do
  let some request ← runtime.control.tryRecv | pure (.ok false)
  unless request.operation matches .close _ do
    releaseAdmission runtime (control := true)
    let allowed ← runtime.state.atomically do
      let state ← get
      match request.operation with
      | .automaticPong _ =>
          pure (state.phase != .terminal && state.peerClose?.isNone)
      | _ => pure (state.phase == .open)
    if !allowed then
      resolveWrite request (.error {
        kind := .closed, message := "WebSocket close handshake has started" })
      return ← servicePendingControls runtime
  let result ← try executeControlWrite runtime request.operation catch error =>
    resolveWrite request (.error {
      kind := .cancelled, message := "WebSocket control write was cancelled" })
    throw error
  if result.isOk then
    match request.operation with
    | .close _ => markCloseSent runtime
    | _ => pure ()
  match request.operation with
  | .close _ => signalCloseWritten runtime result
  | _ => pure ()
  resolveWrite request result
  match result with
  | .error error => pure (.error error)
  | .ok _ =>
      match request.operation with
      | .close _ =>
          pure (.ok true)
      | _ => servicePendingControls runtime

private def sendAutomaticPong (runtime : Runtime) (payload : ByteArray) :
    Async (Except SendError Unit) := do
  let token? ← await (← runtime.controlAdmission.recv)
  if token?.isNone then
    pure (.error { kind := .closed, message := "WebSocket writer is closed" })
  else
    let allowed ← runtime.state.atomically do
      let state ← get
      pure (state.phase != .terminal && state.peerClose?.isNone)
    if !allowed then
      releaseAdmission runtime (control := true)
      pure (.ok ())
    else
      submitClaimed runtime (.automaticPong payload)

private inductive DataWriteResult where
  | sent
  | interruptedByClose
  | failed (error : SendError)

private def sendData (runtime : Runtime) (message : Message.Message) (compress : Bool) :
    Async DataWriteResult := do
  let (payload, compressed) ← if compress then
      match runtime.compression? with
      | none => return .failed {
          kind := .invalidArgument, message := "permessage-deflate was not negotiated" }
      | some session =>
          -- The native compressor is transactional: output-limit leaves its
          -- takeover dictionary untouched, so expansion can safely fall back
          -- to the original message.
          let fragmentBound := runtime.config.fragmentSize *
            runtime.config.limits.maxFragmentsPerMessage
          match ← session.compress message.data
              (min message.data.size (min fragmentBound
                runtime.config.limits.maxMessagePayloadBytes)).toUInt64 with
          | .ok payload => pure (payload, true)
          | .error .outputLimit => pure (message.data, false)
          | .error error => return .failed (sendErrorOfCompression error)
    else
      pure (message.data, false)
  let fragmentSize := runtime.config.fragmentSize
  let count := if payload.isEmpty then 1 else (payload.size + fragmentSize - 1) / fragmentSize
  if count > runtime.config.limits.maxFragmentsPerMessage then
    return .failed {
      kind := .invalidArgument, message := "message exceeds configured fragment limit" }
  for index in [0:count] do
    match ← servicePendingControls runtime with
    | .error error => return .failed error
    | .ok true => return .interruptedByClose
    | .ok false => pure ()
    let start := index * fragmentSize
    let stop := min payload.size (start + fragmentSize)
    let opcode := if index == 0 then
        match message.kind with
        | .text => Frame.Opcode.text
        | .binary => Frame.Opcode.binary
      else
        Frame.Opcode.continuation
    let frame : Frame.Frame := {
      fin := index + 1 == count
      rsv1 := compressed && index == 0
      opcode
      payload := if count == 1 then payload else payload.extract start stop
    }
    match ← sendFrame runtime frame with
    | .ok _ => pure ()
    | .error error => return .failed error
  pure .sent

/-- A bounded group of complete encoded frames shares one native write. Controls
queued before this group retain priority; native writes already in flight remain
subject to the transport's existing cooperative cancellation contract. -/
private def sendTextFrames (runtime : Runtime) (wire : ByteArray) : Async DataWriteResult := do
  match ← servicePendingControls runtime with
  | .error error => return .failed error
  | .ok true => return .interruptedByClose
  | .ok false => pure ()
  match ← runtime.stream.send wire with
  | .ok () => pure .sent
  | .error error => pure (.failed (sendErrorOfTransport error))

private def executeDataWrite (runtime : Runtime) (operation : WriteOperation) : Async DataWriteResult :=
  match operation with
  | .message message compress => sendData runtime message compress
  | .textFrames wire => sendTextFrames runtime wire
  | _ => pure (.failed { kind := .protocol, message := "invalid data operation" })

private def nextWrite (runtime : Runtime) : Async NextWrite := do
  match ← runtime.control.tryRecv with
  | some request => pure (.control (some request))
  | none => runtime.selection

private partial def writerLoop (runtime : Runtime) : Async WriterResult := do
  match ← nextWrite runtime with
  | .data none | .control none =>
      if ← runtime.state.atomically do pure (← get).abortRequested then
        pure .aborted
      else
        pure .stopped
  | .control (some request) =>
      unless request.operation matches .close _ do
        releaseAdmission runtime (control := true)
        let allowed ← runtime.state.atomically do
          let state ← get
          match request.operation with
          | .automaticPong _ =>
              pure (state.phase != .terminal && state.peerClose?.isNone)
          | _ => pure (state.phase == .open)
        if !allowed then
          resolveWrite request (.error {
            kind := .closed, message := "WebSocket close handshake has started" })
          return ← writerLoop runtime
      let result ← try executeControlWrite runtime request.operation catch error =>
        resolveWrite request (.error {
          kind := .cancelled, message := "WebSocket control write was cancelled" })
        throw error
      if result.isOk then
        match request.operation with
        | .close _ => markCloseSent runtime
        | _ => pure ()
      match request.operation with
      | .close _ => signalCloseWritten runtime result
      | _ => pure ()
      resolveWrite request result
      match result with
      | .error error =>
          if error.kind == .invalidArgument then writerLoop runtime
          else pure (.failed error)
      | .ok _ =>
          match request.operation with
          | .close _ => writerLoop runtime
          | _ => writerLoop runtime
  | .data (some request) =>
      releaseAdmission runtime
      match request.operation with
      | .message .. | .textFrames _ =>
          let isOpen ← runtime.state.atomically do pure ((← get).phase == .open)
          if !isOpen then
            resolveWrite request (.error {
              kind := .closed, message := "WebSocket close handshake has started" })
            return ← writerLoop runtime
          let dataResult ← try executeDataWrite runtime request.operation catch error =>
            resolveWrite request (.error {
              kind := .cancelled, message := "WebSocket data write was cancelled" })
            throw error
          match dataResult with
          | .sent =>
              resolveWrite request (.ok ())
              writerLoop runtime
          | .interruptedByClose =>
              resolveWrite request (.error {
                kind := .closed, message := "message interrupted by WebSocket Close" })
              writerLoop runtime
          | .failed error =>
              if error.kind == .compression then
                try bestEffortInternalClose runtime catch exception =>
                  resolveWrite request (.error {
                    kind := .cancelled, message := "WebSocket failure Close was cancelled" })
                  throw exception
              resolveWrite request (.error error)
              if error.kind == .invalidArgument then writerLoop runtime
              else pure (.failed error)
      | _ =>
          let error : SendError := {
            kind := .protocol, message := "control request appeared on the data queue" }
          resolveWrite request (.error error)
          pure (.failed error)

private def notifyReceivers (runtime : Runtime) : BaseIO Unit := do
  let waiters ← runtime.state.atomically do
    let state ← get
    unless state.receiveWaiters.isEmpty do set { state with receiveWaiters := {} }
    pure state.receiveWaiters
  if waiters.isEmpty then return
  for (_, ready) in waiters do ready.resolve ()

private def deliver (runtime : Runtime) (event : Message.Event) :
    BaseIO (Except ReceiveError Unit) := do
  if ← runtime.incoming.trySend event then
    notifyReceivers runtime
    pure (.ok ())
  else
    pure (.error {
      kind := .backpressure,
      message := "WebSocket incoming event capacity was exhausted",
      closeCode? := some .policyViolation })

private def inflateMessage (runtime : Runtime) (message : Message.Message) :
    IO (Except ReceiveError Message.Message) := do
  if !message.compressed then
    pure (.ok message)
  else
    let some session := runtime.compression?
      | pure (.error {
          kind := .protocol, message := "compressed message without negotiated extension",
          closeCode? := some .protocolError })
    match ← session.decompress message.data
        runtime.config.limits.maxMessagePayloadBytes.toUInt64 with
    | .error error => pure (.error (receiveErrorOfCompression error))
    | .ok data =>
        if message.kind == .text then
          match Utf8.validate data with
          | .error error => pure (.error (receiveErrorOfProtocol error))
          | .ok _ => pure (.ok { message with data, compressed := false })
        else
          pure (.ok { message with data, compressed := false })

private inductive PeerCloseAction where
  | reply
  | awaitQueued
  | none

private def notePeerClose (runtime : Runtime) (value replyValue : Message.Close) :
    BaseIO PeerCloseAction :=
  runtime.state.atomically do
    let state ← get
    let action := if state.localClose?.isNone && state.phase == .open then
        PeerCloseAction.reply
      else if state.phase == .closeQueued then
        PeerCloseAction.awaitQueued
      else
        PeerCloseAction.none
    set {
      state with
      peerClose? := some value
      phase := if action matches .reply then .closeQueued else state.phase
      localClose? := if action matches .reply then some replyValue else state.localClose?
    }
    pure action

private def processEvent (runtime : Runtime) (event : Message.Event) :
    Async (Except ReceiveError Bool) := do
  match event with
  | .message _ => pure (.ok true)
  | .ping payload =>
      match ← sendAutomaticPong runtime payload with
      | .error error => pure (.error {
          kind := if error.kind == .timeout then .timeout else .transport,
          message := s!"automatic Pong failed: {error.message}" })
      | .ok _ => pure (.ok true)
  | .pong _ => pure (.ok true)
  | .close value =>
      let replyValue := match Message.Close.create runtime.role value.code? value.reason with
        | .ok close => close
        | .error _ => (Message.Close.create runtime.role (some .normalClosure) "").toOption.get!
      let action ← notePeerClose runtime value replyValue
      match action with
      | .reply =>
        signalCloseStarted runtime
        match ← submitForcedClose runtime replyValue with
        | .error error => return .error {
            kind := if error.kind == .timeout then .timeout else .transport,
            message := s!"Close response failed: {error.message}" }
        | .ok _ => pure ()
      | .awaitQueued =>
        match ← Async.ofTask runtime.closeWritten.result? with
        | some (.ok _) => pure ()
        | some (.error error) => return .error {
            kind := if error.kind == .timeout then .timeout else .transport,
            message := s!"queued Close failed: {error.message}" }
        | none => return .error {
            kind := .cancelled, message := "queued Close completion was dropped" }
      | .none => pure ()
      pure (.ok false)

private def failReader (runtime : Runtime) (error : ReceiveError) : Async ReaderResult := do
  if let some code := error.closeCode? then
    if let .ok close := Message.Close.create runtime.role (some code) "" then
      -- `submitClose` resolves only after the sole writer has put the Close on
      -- the transport. Failure handling may then abort without dropping the
      -- protocol-mandated best-effort Close frame.
      discard <| submitClose runtime close
  pure (.failed error)

private def failProtocolAfterPublishedData (runtime : Runtime) (error : Error)
    (publishedData : Bool) : Async ReaderResult := do
  if publishedData then
    -- Preserve wire order across the application boundary as well as the
    -- parser boundary. Give an already-published message a bounded handoff
    -- before the failure Close takes ownership of the writer.
    -- Register under the abort lock so retirement cannot miss a late timer.
    let handoff? ← runtime.state.atomically do
      if (← get).abortRequested then return none
      let handoff ← Async.toIO <|
        Ws.Internal.waitTaskWithin (AsyncTask.ofPurePromise runtime.closeFinished) 5
      modify fun state => { state with protocolHandoff? := some handoff }
      return some handoff
    let some handoff := handoff? | return .aborted
    if ← Async.ofAsyncTask handoff then return .aborted
  failReader runtime (receiveErrorOfProtocol error)

private inductive ReadyDataResult where
  | paused (offset : Nat) (publishedData : Bool)
  | invalid (error : Error) (publishedData : Bool)
  | failed (error : ReceiveError)
  deriving Inhabited

/-- Publish a consecutive run of already-validated complete data frames in one
BaseIO action. Stop before any frame that requires Message state or asynchronous
control/compression work. Failure variants preserve the existing handoff policy. -/
private partial def deliverReadyData (runtime : Runtime) (validatedText : Bool)
    (decoder : @& Message.Decoder) (frames : @& Array Frame.Frame)
    (offset : Nat) (publishedData : Bool) : BaseIO ReadyDataResult := do
  if !validatedText then return .paused offset publishedData
  if h : offset < frames.size then
    let frame := frames[offset]
    if frame.fin && !frame.rsv1 && !decoder.receivedClose && decoder.fragment?.isNone &&
        (frame.opcode == .text || frame.opcode == .binary) then
      if frame.payload.size > decoder.limits.maxMessagePayloadBytes then
        return .invalid
          (Error.messageTooBig "WebSocket message exceeds the configured payload limit")
          publishedData
      let event : Message.Event := .message {
        kind := if frame.opcode == .text then .text else .binary
        data := frame.payload }
      match ← deliver runtime event with
      | .ok _ => deliverReadyData runtime validatedText decoder frames (offset + 1) true
      | .error error => return .failed error
    else return .paused offset publishedData
  else return .paused offset publishedData

private partial def readerLoop (runtime : Runtime) (frameDecoder : Frame.Decoder)
    (messageDecoder : Message.Decoder) (publishedData : Bool := false) : Async ReaderResult := do
  match ← runtime.stream.recv? with
  | .error error => pure (.failed (receiveErrorOfTransport error))
  | .ok none =>
      let peerClose? ← runtime.state.atomically do pure (← get).peerClose?
      if peerClose?.isSome then pure .clean else pure .endOfStream
  | .ok (some chunk) =>
      let batch := frameDecoder.feedBatch chunk
      let frameDecoder := batch.decoder
      let mut decoder := messageDecoder
      let mut publishedData := publishedData
      let mut cursor := 0
      while cursor < batch.frames.size do
        match ← deliverReadyData runtime frameDecoder.validateTextPayload decoder
            batch.frames cursor publishedData with
        | .paused next published => cursor := next; publishedData := published
        | .invalid error published =>
          return ← failProtocolAfterPublishedData runtime error published
        | .failed error => return ← failReader runtime error
        if h : cursor < batch.frames.size then
          let frame := batch.frames[cursor]
          cursor := cursor + 1
          let (next, events) ← match decoder.feed frame with
            | .ok result => pure result
            | .error error =>
                return ← failProtocolAfterPublishedData runtime error publishedData
          decoder := next
          for event in events do
            match event with
            | .message message =>
                if message.compressed then
                  let observable ← match ← inflateMessage runtime message with
                    | .error error => return ← failReader runtime error
                    | .ok message => pure (.message message)
                  match ← deliver runtime observable with
                  | .ok _ => publishedData := true
                  | .error error => return ← failReader runtime error
                else
                  -- The decoder already owns this exact uncompressed event;
                  -- skip the no-op IO inflation result and a new event wrapper.
                  match ← deliver runtime event with
                  | .ok _ => publishedData := true
                  | .error error => return ← failReader runtime error
            | .ping payload =>
                -- Protocol control is serviced before application publication,
                -- so a full incoming queue cannot suppress the mandatory Pong.
                match ← sendAutomaticPong runtime payload with
                | .ok _ => pure ()
                | .error error => return ← failReader runtime {
                    kind := if error.kind == .timeout then .timeout else .transport,
                    message := s!"automatic Pong failed: {error.message}" }
                match ← deliver runtime event with
                | .ok _ => pure ()
                | .error error => return ← failReader runtime error
            | .pong _ =>
                match ← deliver runtime event with
                | .ok _ => pure ()
                | .error error => return ← failReader runtime error
            | .close _ =>
                -- Stop Message-level decoding at the peer Close. In particular,
                -- data following Close in the same transport chunk cannot
                -- replace the exact Close reply with a later protocol error.
                match ← processEvent runtime event with
                | .error error => return ← failReader runtime error
                | .ok _ => pure ()
                -- A peer Close is terminal protocol state. Publish it when room
                -- remains, but never let application backpressure prevent the
                -- reply or turn a completed handshake into another failure.
                discard <| deliver runtime event
                return .clean
      if let some error := batch.error? then
        return ← failProtocolAfterPublishedData runtime error publishedData
      readerLoop runtime frameDecoder decoder publishedData

private def ownedReader (runtime : Runtime) : Async ReaderResult :=
  try
    readerLoop runtime
      (Frame.Decoder.new runtime.role runtime.config.limits runtime.compression?.isSome
        (validateTextPayload := true))
      (Message.Decoder.new runtime.role runtime.config.limits)
  catch error =>
    if ← runtime.state.atomically do pure (← get).abortRequested then
      pure .aborted
    else
      pure (.failed { kind := .transport, message := toString error })

private def ownedWriter (runtime : Runtime) : Async WriterResult :=
  try writerLoop runtime catch error =>
    if ← runtime.state.atomically do pure (← get).abortRequested then
      pure .aborted
    else
      pure (.failed { kind := .transport, message := toString error })

private inductive FirstResult where
  | reader (result : ReaderResult)
  | writer (result : WriterResult)
  | deadline
  | abort

/-- Retirement can block either before or after its first suspension. Its
synchronous prefix runs separately, and a single dedicated continuation
handles both the deadline and publication. Neither path waits for a worker. -/
private def monitorRetirement (task : AsyncTask Unit) (deadlineMs : Nat)
    (finish : Option (Except IO.Error Unit) → IO Termination) : IO (AsyncTask Termination) := do
  let race ← Ws.Internal.DeadlineRace.start deadlineMs (pure task)
  IO.mapTask (t := race.ready) (prio := .dedicated) fun _ => do
    race.timer.stop
    if (← IO.hasFinished task) && (← IO.monoMsNow) < deadlineMs then
      finish (some task.get)
    else
      finish none

private def snapshotTermination (runtime : Runtime) (kind : TerminationKind)
    (detail? : Option String := none) : BaseIO Termination := do
  let (termination, pending) ← runtime.state.atomically do
    let state ← get
    -- An abort may interrupt retirement even after a successful finishSend.
    let (kind, detail?) := if kind == .clean && state.abortRequested then
        (.aborted, some "WebSocket connection was aborted")
      else (kind, detail?)
    set { state with phase := .terminal, pendingWrites := #[] }
    pure (({ kind, localClose? := state.localClose?, peerClose? := state.peerClose?, detail? } : Termination),
      state.pendingWrites)
  -- Resolve after unlocking: a resumed sender removes its own registration.
  -- The terminal phase rejects every registration racing this snapshot.
  for (_, completion) in pending do
    completion.resolve (.error (terminalSendError termination))
  discard <| runtime.terminal.resolve termination
  notifyReceivers runtime
  pure termination

private def rememberReceiveError (runtime : Runtime) (error : ReceiveError) : BaseIO Unit :=
  runtime.state.atomically do
    modify fun state =>
      if state.terminalReceiveError?.isSome then state
      else { state with terminalReceiveError? := some error }

private def waitCloseDeadline (runtime : Runtime) : Async Unit := do
  unless ← Ws.Internal.waitTaskWithin (AsyncTask.ofPurePromise runtime.closeFinished)
      runtime.config.closeTimeoutMs do
    let shouldAbort ← runtime.state.atomically do
      let state ← get
      if state.phase == .terminal || (← runtime.closeFinished.isResolved) then pure false
      else
        set { state with closeTimedOut := true }
        pure true
    if shouldAbort then runtime.stream.abort

private def closeDeadlineLoop (runtime : Runtime) : Async Unit := do
  match ← Async.ofTask runtime.closeStarted.result? with
  | none => pure ()
  | some _ => waitCloseDeadline runtime

private def signalCloseFinished (runtime : Runtime) : BaseIO Unit := do
  discard <| runtime.closeFinished.resolve ()

private inductive FinishSendResult where
  | completed (result : Except Transport.Failure Unit)
  | deadline
  | abort
  deriving Repr

private inductive WriterStopResult where
  | completed (result : WriterResult)
  | deadline
  | abort

private def awaitWriterUntilLifecycle (writer : AsyncTask WriterResult)
    (deadline abortSignal : AsyncTask Unit) : Async WriterStopResult := do
  try
    Selectable.one #[
      Selectable.case (asyncTaskSelector writer) fun result => pure (.completed result),
      Selectable.case (asyncTaskSelector deadline) fun _ => pure .deadline,
      Selectable.case (asyncTaskSelector abortSignal) fun _ => pure .abort
    ]
  catch _ => pure (.completed .aborted)

private def finishSendUntilLifecycle (runtime : Runtime) (deadline abortSignal : AsyncTask Unit) :
    Async FinishSendResult := do
  let action ← Async.toIO runtime.stream.finishSend
  let attempted : Except IO.Error FinishSendResult ← try
      let winner : FinishSendResult ← Selectable.one #[
        Selectable.case (asyncTaskSelector action) fun result =>
          pure (FinishSendResult.completed result),
        Selectable.case (asyncTaskSelector deadline) fun _ =>
          pure FinishSendResult.deadline,
        Selectable.case (asyncTaskSelector abortSignal) fun _ =>
          pure FinishSendResult.abort
      ]
      pure (Except.ok winner)
    catch error => pure (Except.error error)
  match attempted with
  | .error error =>
      runtime.stream.abort
      IO.cancel action
      signalCloseFinished runtime
      try discard <| Async.ofAsyncTask deadline catch _ => pure ()
      pure (.completed (.error (Transport.Failure.io "finish WebSocket send side" error)))
  | .ok (.completed result) =>
      -- Join the exact retained deadline before reading closeTimedOut. If its
      -- wakeup raced this completion, its state update is now visible.
      signalCloseFinished runtime
      try discard <| Async.ofAsyncTask deadline catch _ => pure ()
      pure (.completed result)
  | .ok .deadline =>
      runtime.stream.abort
      IO.cancel action
      pure .deadline
  | .ok .abort =>
      runtime.stream.abort
      IO.cancel action
      pure .abort

private def finishRuntimeCore (runtime : Runtime) (kind : TerminationKind)
    (detail? : Option String := none) (closeCompression : Bool := true) : IO Termination := do
  closeChannel runtime.incoming
  signalCloseWritten runtime (.error {
    kind := .closed, message := "WebSocket connection terminated before Close was written" })
  -- Both shutdown paths have already joined the Close deadline.
  -- abortSignal is a synchronous view of this promise, so no worker is needed.
  runtime.abortStarted.resolve ()
  if closeCompression then
    if let some compression := runtime.compression? then compression.close
  snapshotTermination runtime kind detail?

private def finishRuntime (runtime : Runtime) : IO (AsyncTask Termination) := do
  let retireBy := (← IO.monoMsNow) + runtime.config.retireTimeoutMs
  let retirement ← EAsync.asTask (prio := .dedicated) runtime.stream.retire
  monitorRetirement retirement retireBy fun
    | some (.ok ()) => finishRuntimeCore runtime .clean
    | some (.error error) => do
        -- TLS can report a writer failure only after draining close_notify.
        runtime.stream.abort
        finishRuntimeCore runtime .transportError
          (some s!"WebSocket transport retirement: {error}")
    | none => do
        runtime.stream.abort
        -- A native socket write may still be in flight. Bound the Lean owner.
        IO.cancel retirement
        finishRuntimeCore runtime .timeout (some "WebSocket transport retirement timed out")

private def abortRuntime (runtime : Runtime) (reader : AsyncTask ReaderResult)
    (writer : AsyncTask WriterResult) (deadline : AsyncTask Unit)
    (kind : TerminationKind) (detail? : Option String) :
    Async (AsyncTask Termination) := do
  let handoff? ← runtime.state.atomically do
    modifyGet fun state => (state.protocolHandoff?, { state with abortRequested := true })
  -- EOF without WebSocket Close still stops both protocol workers. On
  -- HTTP/1, let TLS retirement flush a reciprocal close_notify. HTTP/2
  -- requires stream cancellation when the tunnel ended prematurely. On
  -- failure the TLS adapter wakes ordinary writers with session.abort,
  -- preserving any local fatal alert for the bounded retirement below.
  let gracefulEof := kind == .endOfStream && runtime.stream.version == .http1
  unless gracefulEof do runtime.stream.abort
  signalCloseWritten runtime (.error {
    kind := if kind == .timeout then .timeout else .cancelled,
    message := detail?.getD "WebSocket connection was aborted" })
  closeWriterChannels runtime
  signalCloseFinished runtime
  signalCloseStarted runtime
  -- Selectable.one unregisters the handoff timer before returning. Join just
  -- that race outside the lock, even if the bounded reader join later expires.
  if let some handoff := handoff? then discard <| awaitReady handoff
  -- Signalling closeFinished only schedules selector cleanup. Join the Close
  -- deadline before the retirement monitor can publish on timeout.
  discard <| awaitReady deadline
  -- Begin adapter retirement before waiting on children. It may wake a native
  -- send/ack waiter that prompt protocol abort alone cannot interrupt.
  let retireBy := (← IO.monoMsNow) + runtime.config.retireTimeoutMs
  let retirement ← EAsync.asTask (prio := .dedicated) runtime.stream.retire
  IO.cancel reader
  IO.cancel writer
  -- Join the already running tasks under one budget, preserving the original
  -- failure even when a child fails or misses the deadline.
  let stopped := Task.bind reader (sync := true) fun _ =>
    Task.bind writer (sync := true) fun _ => retirement
  monitorRetirement stopped retireBy fun result => do
    match result with
    | none =>
        if gracefulEof then runtime.stream.abort
        IO.cancel retirement
    | some (.error _) => runtime.stream.abort
    | some (.ok ()) => pure ()
    -- An abandoned child can still be inside zlib. Let it retain the contexts
    -- until the native operation and the child have both finished.
    finishRuntimeCore runtime kind detail?
      (closeCompression := (← IO.hasFinished reader) && (← IO.hasFinished writer))

private def ownerLoop (runtime : Runtime) (reader : AsyncTask ReaderResult)
    (writer : AsyncTask WriterResult) (deadline abortSignal : AsyncTask Unit) :
    Async (AsyncTask Termination) := do
  let first : FirstResult ← Selectable.one #[
    Selectable.case (asyncTaskSelector reader) fun result => pure (.reader result),
    Selectable.case (asyncTaskSelector writer) fun result => pure (.writer result),
    Selectable.case (asyncTaskSelector deadline) fun _ => pure .deadline,
    Selectable.case (asyncTaskSelector abortSignal) fun _ => pure .abort
  ]
  match first with
  | .reader .clean =>
      closeWriterChannels runtime
      -- Closed queues wake an idle writer naturally. Forced cancellation while
      -- it is suspended in channel selection does not complete promptly in the
      -- pinned runtime and can consume the entire close deadline.
      match ← awaitWriterUntilLifecycle writer deadline abortSignal with
      | .deadline =>
          return ← abortRuntime runtime reader writer deadline .timeout
            (some "WebSocket close handshake timed out while stopping the writer")
      | .abort =>
          return ← abortRuntime runtime reader writer deadline .aborted
            (some "WebSocket connection was aborted while stopping the writer")
      | .completed (.failed error) =>
          return ← abortRuntime runtime reader writer deadline
            .transportError (some error.message)
      | .completed _ => pure ()
      let finishResult ← finishSendUntilLifecycle runtime deadline abortSignal
      let state ← runtime.state.atomically do pure (← get)
      if state.abortRequested || finishResult matches .abort then
        abortRuntime runtime reader writer deadline .aborted
          (some "WebSocket connection was aborted")
      else if state.closeTimedOut || finishResult matches .deadline then
        abortRuntime runtime reader writer deadline .timeout
          (some "WebSocket close handshake timed out")
      else if let .completed (.error error) := finishResult then
        abortRuntime runtime reader writer deadline .transportError (some error.message)
      else
        finishRuntime runtime
  | .reader .endOfStream =>
      let state ← runtime.state.atomically do pure (← get)
      if state.abortRequested then
        abortRuntime runtime reader writer deadline .aborted
          (some "WebSocket connection was aborted")
      else if state.closeTimedOut then
        abortRuntime runtime reader writer deadline .timeout
          (some "WebSocket close handshake timed out")
      else
        abortRuntime runtime reader writer deadline .endOfStream
          (some "transport ended before a Close frame")
  | .reader (.failed error) =>
      let state ← runtime.state.atomically do pure (← get)
      let preservedError := if state.closeTimedOut then {
          kind := ReceiveErrorKind.timeout
          message := "WebSocket close handshake timed out"
        } else error
      rememberReceiveError runtime preservedError
      let kind := if state.abortRequested then TerminationKind.aborted
        else if state.closeTimedOut || error.kind == .timeout then TerminationKind.timeout
        else if error.kind == .protocol || error.kind == .compression ||
            error.kind == .backpressure then
          TerminationKind.protocolError
        else TerminationKind.transportError
      abortRuntime runtime reader writer deadline kind (some error.message)
  | .reader .aborted =>
      let timedOut ← runtime.state.atomically do pure (← get).closeTimedOut
      abortRuntime runtime reader writer deadline
        (if timedOut then .timeout else .aborted) none
  | .writer (.failed error) =>
      let state ← runtime.state.atomically do pure (← get)
      let kind := if state.abortRequested then TerminationKind.aborted
        else if state.closeTimedOut || error.kind == .timeout then TerminationKind.timeout
        else if error.kind == .protocol || error.kind == .compression then
          TerminationKind.protocolError
        else TerminationKind.transportError
      abortRuntime runtime reader writer deadline kind (some error.message)
  | .writer .stopped =>
      abortRuntime runtime reader writer deadline .aborted (some "WebSocket writer stopped")
  | .writer .aborted => abortRuntime runtime reader writer deadline .aborted none
  | .deadline =>
      abortRuntime runtime reader writer deadline .timeout
        (some "WebSocket close handshake timed out")
  | .abort =>
      abortRuntime runtime reader writer deadline .aborted
        (some "WebSocket connection was aborted")

/-- Start protocol ownership over an already-upgraded byte stream. -/
def start (role : Role) (stream : Transport.ByteStream) (config : Config := {})
    (compression? : Option PerMessageDeflate.Parameters := none) :
    IO (Except SendError Connection) := do
  if config.limits.maxFramePayloadBytes == 0 then
    return .error {
      kind := .invalidArgument, message := "maxFramePayloadBytes must be positive" }
  if config.limits.maxMessagePayloadBytes == 0 then
    return .error {
      kind := .invalidArgument, message := "maxMessagePayloadBytes must be positive" }
  if config.limits.maxFragmentsPerMessage == 0 then
    return .error {
      kind := .invalidArgument, message := "maxFragmentsPerMessage must be positive" }
  if config.fragmentSize == 0 || config.fragmentSize > config.limits.maxFramePayloadBytes then
    return .error {
      kind := .invalidArgument,
      message := "fragmentSize must be between 1 and maxFramePayloadBytes" }
  if config.closeTimeoutMs == 0 || config.retireTimeoutMs == 0 then
    return .error {
      kind := .invalidArgument, message := "close and retire timeouts must be positive" }
  if config.incomingCapacity == 0 then
    return .error {
      kind := .invalidArgument, message := "incomingCapacity must be positive" }
  let mut compressionSession? : Option PerMessageDeflate.Session := none
  match compression? with
  | none => pure ()
  | some parameters =>
      match ← PerMessageDeflate.Session.create role parameters with
      | .ok session => compressionSession? := some session
      | .error error => return .error (sendErrorOfCompression error)
  let state ← Std.Mutex.new {}
  let admission ← Std.CloseableChannel.new (some 1)
  discard <| admission.trySend ()
  let outbound ← Std.CloseableChannel.new (some 1)
  let controlAdmission ← Std.CloseableChannel.new (some 1)
  discard <| controlAdmission.trySend ()
  -- Application controls are admission-limited; Close bypasses admission and
  -- is irrevocably queued, so the control queue itself is unbounded.
  let control ← Std.CloseableChannel.new none
  let closeStarted ← IO.Promise.new
  let closeFinished ← IO.Promise.new
  let closeWritten ← IO.Promise.new
  let abortStarted ← IO.Promise.new
  let terminal ← IO.Promise.new
  let incoming ← Std.CloseableChannel.new (some config.incomingCapacity)
  let selectors : Array (Selectable NextWrite) := #[
    Selectable.case control.recvSelector fun request => pure (.control request),
    Selectable.case outbound.recvSelector fun request => pure (.data request)
  ]
  let selection : Async NextWrite := Selectable.one selectors
  let runtime : Runtime := {
    role, stream, config, compression? := compressionSession?, state,
    admission, outbound, controlAdmission, control, closeStarted, closeFinished, closeWritten,
    abortStarted, terminal, incoming, selection
  }
  let deadline ← Async.toIO (closeDeadlineLoop runtime)
  let abortSignal := AsyncTask.ofPurePromise runtime.abortStarted
  let reader ← Async.toIO (ownedReader runtime)
  let writer ← Async.toIO (ownedWriter runtime)
  -- The supervisor hands ownership to the dedicated retirement task.
  -- Flatten synchronously so public waiters see its exact completion even
  -- if the adapter has suspended and then blocked the only ordinary worker.
  let supervisor ← Async.toIO (ownerLoop runtime reader writer deadline abortSignal)
  let owner := Task.bind supervisor (sync := true) fun
    | .ok retirement => retirement
    | .error error => Task.pure (.error error)
  pure (.ok { runtime, deadline, abortSignal, reader, writer, owner })

private def chooseCompression (connection : Connection) (message : Message.Message)
    (options : SendOptions) : Bool :=
  let requested := options.compress?.getD connection.runtime.config.compressByDefault
  requested && connection.runtime.compression?.isSome &&
    message.data.size >= connection.runtime.config.compressionThreshold

private def sendWithToken (connection : Connection) (message : Message.Message)
    (options : SendOptions) (cancellation? : Option Std.CancellationToken) :
    Async (Except SendError Unit) := do
  if message.compressed then
    pure (.error {
      kind := .invalidArgument, message := "outbound messages must contain uncompressed data" })
  else if message.data.size > connection.runtime.config.limits.maxMessagePayloadBytes then
    pure (.error { kind := .invalidArgument, message := "message exceeds configured limit" })
  else if message.kind == .text then
    match Utf8.validate message.data with
    | .error _ => pure (.error {
        kind := .invalidArgument, message := "outbound text message is not valid UTF-8" })
    | .ok _ =>
        let compress := chooseCompression connection message options
        let count := if message.data.isEmpty then 1 else
          (message.data.size + connection.runtime.config.fragmentSize - 1) /
            connection.runtime.config.fragmentSize
        if !compress && count > connection.runtime.config.limits.maxFragmentsPerMessage then
          pure (.error {
            kind := .invalidArgument, message := "message exceeds configured fragment limit" })
        else
          submitOpen connection.runtime (.message message compress) cancellation?
  else
    let compress := chooseCompression connection message options
    let count := if message.data.isEmpty then 1 else
      (message.data.size + connection.runtime.config.fragmentSize - 1) /
        connection.runtime.config.fragmentSize
    if !compress && count > connection.runtime.config.limits.maxFragmentsPerMessage then
      pure (.error {
        kind := .invalidArgument, message := "message exceeds configured fragment limit" })
    else
        submitOpen connection.runtime (.message message compress) cancellation?

/-- Send with cooperative pre-admission cancellation. Cancellation can prevent
queue admission; after admission it cannot retract the connection-owned
request. A concurrent Close may still reject queued data or interrupt a
fragmented message, and this action reports that eventual outcome. -/
def sendWithCancellation (connection : Connection) (message : Message.Message)
    (cancellation : Std.CancellationToken) (options : SendOptions := {}) :
    Async (Except SendError Unit) :=
  sendWithToken connection message options (some cancellation)

def sendWith (connection : Connection) (message : Message.Message)
    (options : SendOptions := {}) : Async (Except SendError Unit) :=
  sendWithToken connection message options none

def send (connection : Connection) (message : Message.Message) :
    Async (Except SendError Unit) :=
  sendWith connection message

def sendText (connection : Connection) (text : String) (options : SendOptions := {}) :
    Async (Except SendError Unit) :=
  sendWith connection { kind := .text, data := text.toUTF8 } options

def sendBinary (connection : Connection) (data : ByteArray) (options : SendOptions := {}) :
    Async (Except SendError Unit) :=
  sendWith connection { kind := .binary, data } options

def ping (connection : Connection) (payload : ByteArray := ByteArray.empty) :
    Async (Except SendError Unit) :=
  if payload.size > 125 then
    pure (.error { kind := .invalidArgument, message := "Ping payload exceeds 125 bytes" })
  else
    submitOpen connection.runtime (.ping payload)

def pingWithCancellation (connection : Connection) (cancellation : Std.CancellationToken)
    (payload : ByteArray := ByteArray.empty) : Async (Except SendError Unit) :=
  if payload.size > 125 then
    pure (.error { kind := .invalidArgument, message := "Ping payload exceeds 125 bytes" })
  else
    submitOpen connection.runtime (.ping payload) (some cancellation)

def pong (connection : Connection) (payload : ByteArray := ByteArray.empty) :
    Async (Except SendError Unit) :=
  if payload.size > 125 then
    pure (.error { kind := .invalidArgument, message := "Pong payload exceeds 125 bytes" })
  else
    submitOpen connection.runtime (.pong payload)

def pongWithCancellation (connection : Connection) (cancellation : Std.CancellationToken)
    (payload : ByteArray := ByteArray.empty) : Async (Except SendError Unit) :=
  if payload.size > 125 then
    pure (.error { kind := .invalidArgument, message := "Pong payload exceeds 125 bytes" })
  else
    submitOpen connection.runtime (.pong payload) (some cancellation)

/-- After an empty probe, a final event may have arrived before closure.
An open queue still needs a wait. Only a closed, drained queue gives EOF. -/
private def afterEmptyProbe (incoming : Std.CloseableChannel Message.Event) :
    BaseIO (Option (Option Message.Event)) := do
  unless ← incoming.isClosed do return none
  return some (← incoming.tryRecv)

private def receiveResultAfterTermination (connection : Connection)
    (termination : Termination) : BaseIO (Except ReceiveError (Option Message.Event)) := do
  let terminalError? ← connection.runtime.state.atomically do
    pure (← get).terminalReceiveError?
  if let some error := terminalError? then return .error error
  match termination.kind with
  | .clean => pure (.ok none)
  | .protocolError => pure (.error {
      kind := .protocol, message := termination.detail?.getD "WebSocket protocol error" })
  | .timeout => pure (.error {
      kind := .timeout, message := termination.detail?.getD "WebSocket operation timed out" })
  | .aborted => pure (.error {
      kind := .cancelled, message := termination.detail?.getD "WebSocket aborted" })
  | _ => pure (.error {
      kind := .transport, message := termination.detail?.getD "WebSocket transport ended" })

private abbrev ReceiveResult := Except ReceiveError (Option Message.Event)

private def cancelledReceive : ReceiveResult :=
  .error { kind := .cancelled, message := "WebSocket receive was cancelled" }

private inductive IncomingResult where
  | event (value : Message.Event)
  | closed
  | cancelled
  | wait (ready : IO.Promise Unit)

/-- Probe and register under the same lock used by notifyReceivers. An event
racing an empty probe will either be found here or resolve the new promise. -/
private def nextIncoming (runtime : Runtime) (id : Nat) (task : AsyncTask ReceiveResult)
    (cancellation? : Option Std.CancellationToken) : BaseIO IncomingResult :=
  runtime.state.atomically do
    if (← pendingTaskCancelled task) || (← submissionCancelled cancellation?) then
      return .cancelled
    if let some event ← runtime.incoming.tryRecv then return .event event
    -- The owner also resolves abortStarted to join the signal task, but
    -- only after closing the queue. A live queue means an explicit abort.
    let aborting ← runtime.abortStarted.isResolved
    if let some event? ← afterEmptyProbe runtime.incoming then
      if let some event := event? then return .event event
      if ← IO.hasFinished runtime.terminal.result? then return .closed
    else if aborting then return .cancelled
    let ready ← IO.Promise.new
    modify fun state => { state with receiveWaiters := state.receiveWaiters.insert id ready }
    return .wait ready

private def waitForIncoming (connection : Connection) (id : Nat) (task : AsyncTask ReceiveResult)
    (cancelled : Std.CancellationToken) (cancellation? : Option Std.CancellationToken) :
    Async ReceiveResult := do
  repeat
    match ← nextIncoming connection.runtime id task cancellation? with
    | .event event => return .ok (some event)
    | .closed =>
      match ← Async.ofTask connection.runtime.terminal.result? with
      | some termination => return ← receiveResultAfterTermination connection termination
      | none => return cancelledReceive
    | .cancelled => return cancelledReceive
    | .wait ready =>
      waitForNotification ready cancelled cancellation?

private def receiveWithToken (connection : Connection)
    (cancellation? : Option Std.CancellationToken) : Async ReceiveResult := do
  if ← submissionCancelled cancellation? then return cancelledReceive
  if let some event ← connection.runtime.incoming.tryRecv then return .ok (some event)
  withCancellationWatch fun id task cancelled => do
    try
      waitForIncoming connection id task cancelled cancellation?
    finally
      connection.runtime.state.atomically do
        modify fun state => { state with receiveWaiters := state.receiveWaiters.erase id }

/-- Receive one event with cooperative cancellation. A cancelled wait never
leaves a hidden channel consumer behind, so a later receive observes the next
event exactly once. -/
def receiveWithCancellation (connection : Connection)
    (cancellation : Std.CancellationToken) :
    Async (Except ReceiveError (Option Message.Event)) :=
  receiveWithToken connection (some cancellation)

def receive (connection : Connection) :
    Async (Except ReceiveError (Option Message.Event)) :=
  receiveWithToken connection none

def wait (connection : Connection) : Async Termination :=
  Async.ofAsyncTask connection.owner

private def closeWithToken (connection : Connection) (code? : Option CloseCode)
    (reason : String) (cancellation? : Option Std.CancellationToken) :
    Async (Except SendError Termination) := do
  let value ← match Message.Close.create connection.runtime.role code? reason with
    | .ok value => pure value
    | .error error => return .error (sendErrorOfProtocol error)
  match ← submitClose connection.runtime value cancellation? with
  | .error error =>
      if ← IO.hasFinished connection.runtime.terminal.result? then
        match ← Async.ofTask connection.runtime.terminal.result? with
        | some termination =>
            if termination.kind == .clean then pure (.ok termination) else pure (.error error)
        | none => pure (.error error)
      else pure (.error error)
  | .ok _ => pure (.ok (← wait connection))

/-- Start Close with cooperative cancellation before its atomic phase
transition. After transition, exactly one Close is connection-owned and
irrevocable even if the caller stops observing this action. -/
def closeWithCancellation (connection : Connection) (cancellation : Std.CancellationToken)
    (code? : Option CloseCode := some .normalClosure) (reason : String := "") :
    Async (Except SendError Termination) :=
  closeWithToken connection code? reason (some cancellation)

def close (connection : Connection) (code? : Option CloseCode := some .normalClosure)
    (reason : String := "") : Async (Except SendError Termination) :=
  closeWithToken connection code? reason none

/-- Prompt, idempotent abort.  Child tasks are exact retained handles; the
owner observes their cancellation and performs bounded transport retirement. -/
def requestAbort (connection : Connection) : IO Unit := do
  connection.runtime.state.atomically do
    modify fun state => { state with abortRequested := true }
  -- The transport's prompt abort wakes the reader. The retained owner then
  -- observes that normal task completion and exclusively owns forced child
  -- cancellation, joining, and transport retirement. Cancelling children here
  -- would skip their catches and could make the owner's selector fail.
  connection.runtime.stream.abort
  discard <| connection.runtime.abortStarted.resolve ()
  notifySenders connection.runtime
  notifyReceivers connection.runtime

/-- Consume one buffered event without waiting or checking cancellation.
The caller owns cancellation checkpoints around its bounded drain. None makes
no claim about EOF or owner failure; normal receive retains terminal ownership.
Closed buffered events still drain in FIFO order. -/
def tryReceiveBufferedEvent (connection : @& Connection) : BaseIO (Option Message.Event) :=
  connection.runtime.incoming.tryRecv

/-- Probe only buffered events without allocating terminal-result wrappers.
Cancellation refuses consumption; none makes no claim about termination. After
an empty probe, receiveCooperatively remains responsible for waiting and
reporting EOF, owner failure, or cancellation. Closed buffered events still drain. -/
def tryReceiveEventCooperatively (connection : @& Connection)
    (cancellation : @& Std.CancellationToken) : BaseIO (Option Message.Event) := do
  if ← cancellation.isCancelled then return none
  tryReceiveBufferedEvent connection

/-- Nonblocking cooperative probe. Outer none means not ready, while a ready
result preserves receiveCooperatively's event/EOF/error contract. Cancellation
wins before buffered data; a closed queue waits for owner settlement on a later
normal receive rather than hiding a wait inside this probe. -/
def tryReceiveCooperatively (connection : Connection)
    (cancellation : Std.CancellationToken) :
    IO (Option (Except ReceiveError (Option Message.Event))) := do
  if ← cancellation.isCancelled then
    return some (.error {
      kind := .cancelled, message := "WebSocket receive was cancelled" })
  if let some event ← connection.runtime.incoming.tryRecv then
    return some (.ok (some event))
  let some event? ← afterEmptyProbe connection.runtime.incoming | return none
  if let some event := event? then return some (.ok (some event))
  if !(← IO.hasFinished connection.owner) then return none
  match connection.owner.get with
  | .error error => throw error
  | .ok termination => return some (← receiveResultAfterTermination connection termination)

/-- Cooperatively cancellable receive without occupying a shared IO worker.
The caller must retain this action until its cancellation token wins; forced
IO.cancel is supported by receive and receiveWithCancellation. -/
def receiveCooperatively (connection : Connection)
    (cancellation : Std.CancellationToken) :
    Async (Except ReceiveError (Option Message.Event)) := do
  if ← cancellation.isCancelled then
    return .error { kind := .cancelled, message := "WebSocket receive was cancelled" }
  -- Check cancellation before consuming buffered data. Under backlog, avoid
  -- constructing selectors and choosing a random polling order per message.
  if let some event ← connection.runtime.incoming.tryRecv then
    return .ok (some event)
  let selected : Option (Option Message.Event) ← Selectable.one #[
    .case connection.runtime.incoming.recvSelector (fun event => pure (some event)),
    .case cancellation.selector (fun _ => pure none)]
  match selected with
  | none => return .error {
      kind := .cancelled, message := "WebSocket receive was cancelled" }
  | some (some event) => return .ok (some event)
  | some none =>
    let termination? ← Selectable.one #[
      .case (asyncTaskSelector connection.owner) (fun value => pure (some value)),
      .case cancellation.selector (fun _ => pure none)]
    match termination? with
    | none => pure (.error {
        kind := .cancelled, message := "WebSocket receive was cancelled" })
    | some termination => receiveResultAfterTermination connection termination

private def submitCooperatively (connection : Connection) (operation : WriteOperation) :
    Async (Except SendError Unit) := do
  if (← connection.runtime.admission.tryRecv).isNone then
    let some _ ← awaitReady (← connection.runtime.admission.recv)
      | return .error { kind := .closed, message := "WebSocket connection is closed" }
  submitClaimed connection.runtime operation

/-- Send from a retained cooperative task. Once admitted, the connection
owns the write and this action must be joined, not forcibly cancelled. -/
def sendTextCooperatively (connection : Connection) (text : String) :
    Async (Except SendError Unit) := do
  let message : Message.Message := { kind := .text, data := text.toUTF8 }
  if message.data.size > connection.runtime.config.limits.maxMessagePayloadBytes then
    return .error { kind := .invalidArgument, message := "message exceeds configured limit" }
  let compress := chooseCompression connection message {}
  let count := if message.data.isEmpty then 1 else
    (message.data.size + connection.runtime.config.fragmentSize - 1) /
      connection.runtime.config.fragmentSize
  if !compress && count > connection.runtime.config.limits.maxFragmentsPerMessage then
    return .error { kind := .invalidArgument, message := "message exceeds configured fragment limit" }
  submitCooperatively connection (.message message compress)

/-- Unmasked server frames need no effects until the complete wire is admitted.
Keep this loop outside `Async` so each text/fragment does not retain a task
continuation around its pure validation and encoding. -/
@[noinline] private def encodeUnmaskedTextBatch (config : Config) (texts : Array String) :
    Except SendError ByteArray := Id.run do
  let limitFrames := 64
  let limitBytes := 256 * 1024
  let mut wire := ByteArray.empty
  let mut frameCount := 0
  for text in texts do
    let data := text.toUTF8
    if data.size > config.limits.maxMessagePayloadBytes then
      return .error { kind := .invalidArgument, message := "message exceeds configured limit" }
    let fragmentSize := config.fragmentSize
    let count := if data.isEmpty then 1 else (data.size + fragmentSize - 1) / fragmentSize
    if count > config.limits.maxFragmentsPerMessage || frameCount + count > limitFrames then
      return .error { kind := .invalidArgument, message := "text batch exceeds frame budget" }
    for index in [:count] do
      let payload := if count == 1 then data else
        data.extract (index * fragmentSize) (min data.size ((index + 1) * fragmentSize))
      let headerSize := if payload.size < 126 then 2 else if payload.size < 65536 then 4 else 10
      if wire.size + headerSize + payload.size > limitBytes then
        return .error { kind := .invalidArgument, message := "text batch exceeds byte budget" }
      -- The loop's error state otherwise retains the old wire while encodeInto
      -- appends, forcing copy-on-write of its entire prefix. Errors discard the
      -- local batch, so release that state reference before consuming the buffer.
      let output := wire
      wire := ByteArray.empty
      match Frame.encodeInto output .server none {
          fin := index + 1 == count
          opcode := if index == 0 then .text else .continuation
          payload } with
      | .error error => return .error (sendErrorOfProtocol error)
      | .ok encoded =>
        wire := encoded
        frameCount := frameCount + 1
  return .ok wire

/-- Coalesce complete WebSocket text frames into one bounded native write.
All validation precedes admission: an invalidArgument result writes no frames,
so callers can safely fall back to individual sends. Compression uses that
fallback; this path leaves every individual frame boundary and mask intact. -/
def sendTextBatchCooperatively (connection : Connection) (texts : Array String) :
    Async (Except SendError Unit) := do
  if texts.isEmpty then return .ok ()
  if connection.runtime.compression?.isSome then
    return .error {
      kind := .invalidArgument
      message := "batched text requires individual sends when compression is negotiated" }
  if !connection.runtime.role.masksOutbound then
    match encodeUnmaskedTextBatch connection.runtime.config texts with
    | .error error => return .error error
    | .ok wire => return ← submitCooperatively connection (.textFrames wire)
  let limitFrames := 64
  let limitBytes := 256 * 1024
  let mut wire := ByteArray.empty
  let mut frameCount := 0
  for text in texts do
    let data := text.toUTF8
    if data.size > connection.runtime.config.limits.maxMessagePayloadBytes then
      return .error { kind := .invalidArgument, message := "message exceeds configured limit" }
    let fragmentSize := connection.runtime.config.fragmentSize
    let count := if data.isEmpty then 1 else (data.size + fragmentSize - 1) / fragmentSize
    if count > connection.runtime.config.limits.maxFragmentsPerMessage ||
        frameCount + count > limitFrames then
      return .error { kind := .invalidArgument, message := "text batch exceeds frame budget" }
    for index in [:count] do
      let payload := if count == 1 then data else
        data.extract (index * fragmentSize) (min data.size ((index + 1) * fragmentSize))
      let headerSize := (if payload.size < 126 then 2 else if payload.size < 65536 then 4 else 10) + 4
      if wire.size + headerSize + payload.size > limitBytes then
        return .error { kind := .invalidArgument, message := "text batch exceeds byte budget" }
      let key ← match ← randomMaskKey with
        | .ok key => pure key
        | .error error =>
            -- This batch is prepared before admission, outside the writer
            -- loop that normally initiates retirement on a masking failure.
            requestAbort connection
            return .error error
      let encoded ← match Frame.encode connection.runtime.role (some key) {
          fin := index + 1 == count
          opcode := if index == 0 then .text else .continuation
          payload } with
        | .ok bytes => pure bytes
        | .error error => return .error (sendErrorOfProtocol error)
      wire := wire ++ encoded
      frameCount := frameCount + 1
  submitCooperatively connection (.textFrames wire)

end Connection

end Ws
