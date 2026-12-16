module

public import Std.Async.TCP
public import Std.Sync.Mutex
public import Http2.CancellationToken
public import Http2.Tls.Session
public import Ws.Transport.ByteStream

public section

namespace Ws.Transport.Tls

open Std
open Std.Async
open Std.Net

structure Config where
  readSize : UInt64 := 16384
  deriving Inhabited, Repr

private inductive ReadEvent where
  | received (bytes : Option ByteArray)
  | cancelled
  | writerFailed

private inductive FinishState where
  | open
  | running (completion : IO.Promise (Except Failure Unit))
  | finished (result : Except Failure Unit)
  | aborted

private inductive FinishClaim where
  | elected (completion : IO.Promise (Except Failure Unit))
  | waiting (completion : IO.Promise (Except Failure Unit))
  | completed (result : Except Failure Unit)
  | aborted

private def cancelled := Failure.cancelled "TLS transport was cancelled"
private def writerFailed := Failure.closed "TLS record writer failed"

private partial def recvPlaintext (socket : TCP.Socket.Client) (readSize : UInt64)
    (feedInbound : ByteArray → IO (Option ByteArray))
    (isPeerClosed : IO Bool) (receiveEOF : IO Unit)
    (writerFailure? : IO (Option IO.Error)) (writerFailure : Selector Unit)
    (abortToken : Std.CancellationToken) :
    Async (Except Failure (Option ByteArray)) := do
  try
    -- Local termination also sets peerClosed. Preserve the local cause.
    if ← abortToken.isCancelled then return .error cancelled
    if (← writerFailure?).isSome then return .error writerFailed
    -- The last plaintext (including handshake leftovers) and close_notify
    -- can arrive in one read. Don't wait for a TCP FIN after delivering it.
    let event : ReadEvent ← if ← isPeerClosed then pure (.received none) else
      Selectable.one #[
        Selectable.case (socket.recvSelector readSize) fun bytes => pure (.received bytes),
        Selectable.case abortToken.selector fun _ => pure .cancelled,
        Selectable.case writerFailure fun _ => pure .writerFailed
      ]
    match event with
    | .cancelled => pure (.error cancelled)
    | .writerFailed => pure (.error writerFailed)
    | .received none =>
        -- Only an authenticated close is EOF. The session also invalidates
        -- the traffic keys and stops its writer on truncation (RFC 8446 §6.1).
        try
          receiveEOF
          pure (.ok none)
        catch _ =>
          if ← abortToken.isCancelled then return .error cancelled
          if (← writerFailure?).isSome then return .error writerFailed
          pure (.error (Failure.protocol "TLS peer closed TCP connection without close_notify"))
    | .received (some bytes) =>
        match ← feedInbound bytes with
        | none => pure (.ok none)
        | some plaintext =>
            if plaintext.isEmpty then
              recvPlaintext socket readSize feedInbound isPeerClosed receiveEOF
                writerFailure? writerFailure abortToken
            else
              pure (.ok (some plaintext))
  catch error =>
    pure (.error (Failure.io "TLS receive" error))

private def claimFinish (state : Std.Mutex FinishState) : IO FinishClaim := do
  let completion ← IO.Promise.new
  state.atomically do
    match ← get with
    | .open =>
        set (FinishState.running completion)
        pure (.elected completion)
    | .running existing => pure (.waiting existing)
    | .finished result => pure (.completed result)
    | .aborted => pure .aborted

private def awaitFinish (completion : IO.Promise (Except Failure Unit)) :
    FinishIO (Except Failure Unit) := do
  match ← FinishIO.awaitPromise? completion with
  | some result => pure result
  | none => pure (.error (Failure.closed "TLS close_notify completion was dropped"))

private def finishSend (state : Std.Mutex FinishState) (requested : IO.Promise Bool)
    (checkFinish : IO (Except Failure Unit)) : FinishIO (Except Failure Unit) := do
  match ← claimFinish state with
  | .waiting completion => awaitFinish completion
  -- A later fatal read or writer failure invalidates a cached success.
  | .completed (.ok _) => checkFinish
  | .completed (.error error) => pure (.error error)
  | .aborted => pure (.error cancelled)
  | .elected completion =>
      discard <| requested.resolve true
      awaitFinish completion

private def finishOwner (state : Std.Mutex FinishState) (requested : Option Bool)
    (closeNotify : IO Unit) (checkFinish : IO (Except Failure Unit)) : IO Unit := do
  match requested with
  | none | some false => pure ()
  | some true =>
      let shouldRun ← state.atomically do
        match ← get with
        | .running _ => pure true
        | _ => pure false
      if shouldRun then
        let result : Except Failure Unit ← try
          closeNotify
          checkFinish
        catch error =>
          pure (.error (Failure.io "TLS close_notify" error))
        let (completion?, published) ← state.atomically do
          match ← get with
          | .running completion =>
              set (FinishState.finished result)
              pure (some completion, result)
          | .aborted =>
              pure (none, .error cancelled)
          | .finished previous => pure (none, previous)
          | .open => pure (none, result)
        if let some completion := completion? then completion.resolve published

private def abortFinish (state : Std.Mutex FinishState) : IO Unit := do
  let completion? ← state.atomically do
    match ← get with
    | .open =>
        set FinishState.aborted
        pure none
    | .running completion =>
        set FinishState.aborted
        pure (some completion)
    | .finished _ => pure none
    | .aborted => pure none
  if let some completion := completion? then
    completion.resolve (.error cancelled)

private def make (socket : TCP.Socket.Client) (initialInbound : ByteArray)
    (feedInbound : ByteArray → IO (Option ByteArray))
    (isPeerClosed : IO Bool) (receiveEOF : IO Unit)
    (sendAcknowledged : ByteArray → Async Unit)
    (closeNotify : IO Unit) (localClosedCleanly : IO Bool)
    (abortSession : IO Unit) (retireSession : Async Unit)
    (writerFailure? : IO (Option IO.Error)) (writerFailure : Selector Unit)
    (config : Config) : IO ByteStream := do
  let config := if config.readSize == 0 then { config with readSize := 1 } else config
  let pending ← IO.mkRef (if initialInbound.isEmpty then none else some initialInbound)
  let abortToken ← Std.CancellationToken.new
  let finishState ← Std.Mutex.new FinishState.open
  let finishRequested ← IO.Promise.new (α := Bool)
  -- Session.closeNotify is best effort and absorbs connectionClosed. A
  -- fatal session also sets localClosed, even when no alert was queued.
  let checkFinish : IO (Except Failure Unit) := do
    if (← writerFailure?).isSome then return .error writerFailed
    unless ← localClosedCleanly do
      return .error (Failure.closed "TLS send side did not close cleanly")
    pure (.ok ())
  let finishTask ← IO.mapTask (t := finishRequested.result?) (prio := .dedicated) fun requested =>
    finishOwner finishState requested closeNotify checkFinish
  let stop : IO Unit := do
    discard <| Http2.CancellationToken.cancel abortToken
    pending.set none
    abortFinish finishState
    discard <| finishRequested.resolve false
  pure {
    version := .http1
    recvImpl := fun _ => do
      if ← abortToken.isCancelled then return .error cancelled
      match ← pending.modifyGet fun current => (current, none) with
      | some bytes => pure (.ok (some bytes))
      | none =>
          recvPlaintext socket config.readSize feedInbound isPeerClosed receiveEOF
            writerFailure? writerFailure abortToken
    sendImpl := fun bytes => do
      try
        sendAcknowledged bytes
        pure (.ok ())
      catch error =>
        pure (.error (Failure.io "TLS send" error))
    finishSendImpl := fun _ => finishSend finishState finishRequested checkFinish
    abortImpl := do
      stop
      -- The session wakes pending sends immediately. Only a committed local
      -- fatal alert may still drain in retireOwned, before TCP shutdown.
      abortSession
    retireImpl := fun _ => do
      stop
      try Async.ofAsyncTask finishTask catch _ => pure ()
      retireSession
      -- A successful finishSend only confirms admission of close_notify.
      -- The socket write can still fail while retireOwned joins the writer.
      if let some error ← writerFailure? then throw error
  }

/-- Adapt a verified client TLS session for HTTP/1 WebSocket traffic. The
caller must check ALPN and resolve unsolicited application data before the
first request. Only supply buffered input belonging to a started exchange. -/
def ofClientSession (session : Http2.Tls.ClientSession)
    (initialInbound : ByteArray := ByteArray.empty) (config : Config := {}) :
    IO ByteStream :=
  make session.socket initialInbound session.feedInbound session.peerClosed session.receiveEOF
    session.sendAcknowledged session.closeNotify (session.state.atomically do
      let state ← get
      pure (state.localClosed && !state.fatalClosed))
    session.abort session.retireOwned session.writerFailure? session.writerFailureSelector config

/-- Adapt an established server TLS session for HTTP/1 WebSocket traffic. -/
def ofServerSession (session : Http2.Tls.ServerSession)
    (initialInbound : ByteArray := ByteArray.empty) (config : Config := {}) :
    IO ByteStream :=
  make session.socket initialInbound session.feedInbound session.peerClosed session.receiveEOF
    session.sendAcknowledged session.closeNotify (session.state.atomically do
      let state ← get
      pure (state.localClosed && !state.fatalClosed))
    session.abort session.retireOwned session.writerFailure? session.writerFailureSelector config

end Ws.Transport.Tls
