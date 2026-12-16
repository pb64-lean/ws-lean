module

import Ws.Internal.Async
public import Std.Async.TCP
public import Std.Sync.Channel
public import Std.Sync.Mutex
public import Http2.CancellationToken
public import Ws.Transport.ByteStream

public section

namespace Ws.Transport.Plain

open Std
open Std.Async
open Std.Net
open Ws.Internal (waitTaskWithin)

structure Config where
  readSize : UInt64 := 16384
  /-- Maximum cooperative wait for each retained writer/shutdown task during
  direct stream retirement. The connection owner applies its own outer bound. -/
  retireTimeoutMs : Nat := 100
  deriving Inhabited, Repr

private inductive SendPhase where
  | open
  | finishing
  | finished
  | failed (error : Failure)
  | aborted
  deriving Inhabited, BEq

private structure SendState where
  phase : SendPhase := .open
  active : Bool := false
  pending? : Option (IO.Promise (Except Failure Unit)) := none
  shutdown? : Option (AsyncTask Unit) := none

private inductive WriteOperation where
  | send (bytes : ByteArray)
  | finish

private structure WriteRequest where
  operation : WriteOperation
  completion : IO.Promise (Except Failure Unit)

private inductive ReadEvent where
  | received (bytes : Option ByteArray)
  | cancelled

private inductive Claim where
  | claimed
  | waiting (completion : IO.Promise (Except Failure Unit))
  | busy
  | finished
  | failed (error : Failure)
  | aborted

private def claimSend (state : Std.Mutex SendState)
    (completion : IO.Promise (Except Failure Unit)) : BaseIO Claim :=
  state.atomically do
    let current ← get
    match current.phase with
    | .aborted => pure .aborted
    | .finishing | .finished | .failed _ => pure .finished
    | .open =>
        if current.active then
          pure .busy
        else
          set { current with active := true, pending? := some completion }
          pure .claimed

private def claimFinish (state : Std.Mutex SendState)
    (completion : IO.Promise (Except Failure Unit)) : BaseIO Claim :=
  state.atomically do
    let current ← get
    match current.phase with
    | .aborted => pure .aborted
    | .finished => pure .finished
    | .failed error => pure (.failed error)
    | .finishing =>
        match current.pending? with
        | some pending => pure (.waiting pending)
        | none => pure .busy
    | .open =>
        if current.active then
          pure .busy
        else
          set { current with
            phase := .finishing, active := true, pending? := some completion }
          pure .claimed

/-- Build the shared registered readiness/receive race with an explicitly
chosen initial action. Plain's indefinite wait supplies `pure none`; public
polling supplies the existing probe without duplicating read ownership logic. -/
private def recvSelectorWithTry (socket : TCP.Socket.Client) (size : UInt64)
    (tryReceive : Async (Option (Option ByteArray))) : Selector (Option ByteArray) := {
  tryFn := tryReceive
  registerFn := fun waiter => do
    let readable ← socket.native.waitReadable
    -- Starting a native read can lock the libuv loop. Keep this callback on
    -- its normal worker instead of running inline on the readiness producer.
    BaseIO.chainTask readable.result? fun
      | none => pure ()
      | some readiness =>
        waiter.race (pure ()) fun winner => do
          match readiness with
          | .error error => winner.resolve (.error error)
          | .ok _ =>
            match ← (socket.native.recv? size).toBaseIO with
            | .error error => winner.resolve (.error error)
            | .ok pending =>
              -- Capture only result?, not the native Promise: cancellation
              -- drops the latter and must still make the callback observe none.
              BaseIO.chainTask (sync := true) pending.result? fun
                | some result => winner.resolve result
                | none => winner.resolve (.error (IO.userError
                    "the promise linked to the Async was dropped"))
  unregisterFn := socket.native.cancelRecv
}

/-- A cancellable TCP selector without the pinned Std selector's blocking
`Async.block` bridge. Readability claims the selector before starting the native
read, so losing cancellation never consumes input. Exactly one receive owner
may use this socket, as with the public TCP receive APIs. -/
def recvSelector (socket : TCP.Socket.Client) (size : UInt64) : Selector (Option ByteArray) :=
  recvSelectorWithTry socket size do
    let readable ← socket.native.waitReadable
    if ← readable.isResolved then
      -- The read is a separate libuv request even after readiness. Await its
      -- promise cooperatively instead of blocking a scheduler worker.
      let bytes ← socket.recv? size
      return some bytes
    else
      socket.native.cancelRecv
      return none

/-- Internal to Plain's indefinite receive/terminal-abort wait. Skip the
speculative readiness probe and go directly to the existing registered race.
The public selector retains its polling behavior for HTTP/timeouts/tryOne.
If abort is already sticky, it wins before any native read is registered. -/
private def recvWaitSelector (socket : TCP.Socket.Client) (size : UInt64) :
    BaseIO (Selector (Option ByteArray)) := do
  let registered ← IO.mkRef false
  let selector := recvSelectorWithTry socket size (pure none)
  return { selector with
    registerFn := fun waiter => do
      selector.registerFn waiter
      registered.set true
    unregisterFn := do
      -- Selectable.one also cleans up skipped and failed registrations. A
      -- rejected waitReadable leaves the socket's existing read owner intact.
      if ← registered.get then selector.unregisterFn }

private def recv (socket : TCP.Socket.Client) (config : Config)
    (abortToken : Std.CancellationToken) : Async (Except Failure (Option ByteArray)) := do
  try
    let read ← recvWaitSelector socket config.readSize
    let event : ReadEvent ← Selectable.one #[
      Selectable.case read fun bytes =>
        pure (ReadEvent.received bytes),
      Selectable.case abortToken.selector fun _ => pure ReadEvent.cancelled
    ]
    match event with
    | .received bytes => pure (.ok bytes)
    | .cancelled => pure (.error (Failure.cancelled "transport was cancelled"))
  catch error =>
    pure (.error (Failure.io "receive" error))

private def completeWrite (state : Std.Mutex SendState) (request : WriteRequest)
    (result : Except Failure Unit) : BaseIO Unit := do
  let result ← state.atomically do
    let current ← get
    if current.phase == .aborted then return .error Failure.cancelled
    let phase := match result with
      | .error error => .failed error
      | .ok _ => match request.operation with
        | .send _ => current.phase
        | .finish => .finished
    set { current with phase, active := false, pending? := none }
    pure result
  request.completion.resolve result

/-- A completed task is safe to read immediately. Pending tasks keep a cheap,
nonblocking result conversion on their producer thread instead of scheduling a
separate task only to wrap the value in `Except.ok`. -/
private def awaitReady (task : Task α) : Async α := do
  if ← IO.hasFinished task then return task.get
  Async.ofAsyncTask (task.map (sync := true) Except.ok)

private def recvReady (requests : Std.CloseableChannel α) : Async (Option α) := do
  if let some value ← requests.tryRecv then return some value
  awaitReady (← requests.recv)

/-- TCP shutdown is one-shot. Retirement must observe the exact task started
by finishSend, including its error or an abort racing its completion. -/
private def shutdownOnce (socket : TCP.Socket.Client) : AtomicT SendState IO (AsyncTask Unit) := do
  if let some task := (← get).shutdown? then return task
  let task ← Async.toIO socket.shutdown
  modify fun state => { state with shutdown? := some task }
  return task

private def write (socket : TCP.Socket.Client) (state : Std.Mutex SendState)
    (operation : WriteOperation) : Async (Except Failure Unit) := do
  -- Register the native operation under the same lock as abort. Async.toIO
  -- starts the TCP request synchronously. Only await it after unlocking.
  let pending? : Option (AsyncTask Unit) ← state.atomically (m := IO) do
    if (← get).phase == .aborted then return none
    match operation with
    | .send bytes => return some (← Async.toIO (socket.send bytes))
    | .finish => return some (← shutdownOnce socket)
  let some pending := pending? | return .error Failure.cancelled
  try
    Async.ofAsyncTask pending
    pure (.ok ())
  catch error =>
    let name := match operation with
      | .send _ => "send"
      | .finish => "finish send"
    pure (.error (Failure.io name error))

private partial def writerLoop (socket : TCP.Socket.Client)
    (state : Std.Mutex SendState) (requests : Std.CloseableChannel WriteRequest) :
    Async Unit := do
  match ← recvReady requests with
  | none => pure ()
  | some request =>
      let result ← write socket state request.operation
      completeWrite state request result
      match result, request.operation with
      | .ok _, .send _ => writerLoop socket state requests
      | _, _ =>
          discard <| requests.close.toBaseIO
          pure ()

/-- Sends suspend cooperatively. Half-close waits on its dedicated thread.
Both use the same admission and completion logic, including abort races. -/
private def submit [Monad m] [MonadLiftT BaseIO m] (wait : {α : Type} → Task α → m α)
    (state : Std.Mutex SendState)
    (requests : Std.CloseableChannel WriteRequest) (operation : WriteOperation) :
    m (Except Failure Unit) := do
  let completion ← IO.Promise.new
  let claim ← match operation with
    | .send _ => claimSend state completion
    | .finish => claimFinish state completion
  let pending ← match claim with
    | .busy => return .error (Failure.protocol "concurrent transport writes are not supported")
    | .finished =>
        match operation with
        | .finish => return .ok ()
        | .send _ => return .error (Failure.closed "transport send direction is closed")
    | .failed error => return .error error
    | .aborted => return .error Failure.cancelled
    | .waiting pending => pure pending
    | .claimed =>
        let request := { operation, completion : WriteRequest }
        unless ← requests.trySend request do
          if let .error _ ← wait (← requests.send request) then
            -- Read the same result as joiners if abort won the race.
            completeWrite state request (.error (Failure.closed "transport writer is closed"))
        pure completion
  match ← wait pending.result? with
  | some result => pure result
  | none => pure (.error (Failure.closed "transport writer completion was dropped"))

private def abortWriter (state : Std.Mutex SendState)
    (requests : Std.CloseableChannel WriteRequest) (owner : AsyncTask Unit) : IO Unit := do
  let pending? ← state.atomically do
    let current ← get
    if let .failed _ := current.phase then return none
    set { current with phase := .aborted, active := false, pending? := none }
    pure current.pending?
  if let some completion := pending? then
    completion.resolve (.error Failure.cancelled)
  discard <| requests.close.toBaseIO
  IO.cancel owner

private def retire (socket : TCP.Socket.Client) (state : Std.Mutex SendState)
    (requests : Std.CloseableChannel WriteRequest) (owner : AsyncTask Unit)
    (config : Config) : Async Unit := do
  discard <| requests.close.toBaseIO
  unless ← waitTaskWithin owner config.retireTimeoutMs do
    abortWriter state requests owner
  -- An in-flight native write or shutdown may outlive cooperative cancellation.
  let shutdown ← state.atomically (m := IO) (shutdownOnce socket)
  unless ← waitTaskWithin shutdown config.retireTimeoutMs do
    IO.cancel shutdown
    throw (IO.userError "plaintext socket shutdown timed out")
  Async.ofAsyncTask shutdown
  if ← IO.hasFinished owner then Async.ofAsyncTask owner

/-- Adapt an already-connected plaintext socket.  The returned stream does not
own connection establishment. Aborting synchronously stops the retained writer,
wakes its acknowledged caller and any pending receive, and leaves bounded
write-side shutdown to `retire`; the pinned socket API provides no separate
full-close primitive. -/
def ofSocket (socket : TCP.Socket.Client) (config : Config := {}) : IO ByteStream := do
  let abortToken ← Std.CancellationToken.new
  let sendState ← Std.Mutex.new {}
  let requests ← Std.CloseableChannel.new (some 1)
  let writer ← Async.toIO (writerLoop socket sendState requests)
  let config := if config.readSize == 0 then { config with readSize := 1 } else config
  pure {
    version := .http1
    recvImpl := fun _ => recv socket config abortToken
    sendImpl := fun bytes => submit awaitReady sendState requests (.send bytes)
    finishSendImpl := fun _ => submit FinishIO.awaitTask sendState requests .finish
    abortImpl := do
      abortWriter sendState requests writer
      discard <| Http2.CancellationToken.cancel abortToken
        (reason := Std.CancellationReason.cancel)
    retireImpl := fun _ => retire socket sendState requests writer config
  }

end Ws.Transport.Plain
