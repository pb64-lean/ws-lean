module

import Ws.Internal.Async
public import Http2.CancellationToken
public import Http2.ExtendedConnect
public import Ws.Transport.ByteStream

public section

namespace Ws.Transport.Http2

open Std.Async

open Ws.Internal (asyncTaskSelector waitTaskWithin)

private def joinAfterAbort (task : AsyncTask α) : Async α := do
  unless ← waitTaskWithin task 50 do
    IO.cancel task
    unless ← waitTaskWithin task 50 do
      throw (IO.userError "HTTP/2 tunnel cancellation timed out")
  Async.ofAsyncTask task

private inductive LifecycleEvent where
  | tunnelEnded (result : Except Http2.Error Unit)
  | abortRequested

private def checkWait (result : Except Http2.Error Unit) : IO Unit := do
  if let .error error := result then
    throw (IO.userError s!"HTTP/2 tunnel error {error.code.toNat}: {error.message}")

private def lifecycleOwner (tunnel : Http2.ExtendedConnect.Tunnel)
    (aborted : Task (Option Unit)) : Async Unit := do
  -- One retained waiter owns observation and removal of the HTTP/2 stream for
  -- the adapter's entire lifetime.  Abort work is also retained here, so the
  -- synchronous ByteStream abort hook never launches detached teardown.
  let waitTask ← Async.toIO tunnel.wait
  let event : LifecycleEvent ← Selectable.one #[
    Selectable.case (asyncTaskSelector waitTask) fun result => pure (.tunnelEnded result),
    Selectable.case (asyncTaskSelector (aborted.map (sync := true) Except.ok)) fun
      | some () => pure .abortRequested
      -- The caller may drop the stream while retaining only its retirement.
      | none => return .tunnelEnded (← Async.ofAsyncTask waitTask)
  ]
  match event with
  | .tunnelEnded result => checkWait result
  | .abortRequested =>
      -- Real tunnel cancellation wakes `wait`.  Faulty implementations still
      -- cannot retain this adapter owner forever.
      try joinAfterAbort (← Async.toIO tunnel.cancel)
      finally checkWait (← joinAfterAbort waitTask)

private def failure (error : Http2.Error) : Failure :=
  match error.scope with
  | .localInput =>
      if error.code == .cancel then Failure.cancelled error.message
      else Failure.protocol error.message
  | .stream _ => Failure.reset error.code.toNat error.message
  | .connection =>
      if error.code == .protocolError then Failure.protocol error.message
      else Failure.reset error.code.toNat error.message

private def recv (tunnel : Http2.ExtendedConnect.Tunnel) :
    Async (Except Failure (Option ByteArray)) := do
  match ← tunnel.recv? with
  | .ok bytes => pure (.ok bytes)
  | .error status => pure (.error (failure status))

private def send (tunnel : Http2.ExtendedConnect.Tunnel) (bytes : ByteArray) :
    Async (Except Failure Unit) := do
  match ← tunnel.send bytes with
  | .ok _ => pure (.ok ())
  | .error status => pure (.error (failure status))

private def finishSend (tunnel : Http2.ExtendedConnect.Tunnel) (aborted : Task (Option Unit)) :
    FinishIO (Except Failure Unit) := do
  -- The tunnel owns the asynchronous END_STREAM acknowledgement. Wait on
  -- this thread, with a direct wake from abort even if the tunnel stalls.
  let pending ← Async.toIO tunnel.closeSend
  let settled := Task.map (sync := true) (fun _ => none) pending
  if (← IO.waitAny [settled, aborted]).isSome && !(← IO.hasFinished pending) then
    IO.cancel pending
    return .error Failure.cancelled
  match ← AsyncTask.block pending with
  | .ok _ => pure (.ok ())
  | .error status => pure (.error (failure status))

/-- Adapt one successful RFC 8441 extended CONNECT stream. Abort signaling is
sticky and synchronous. A retained lifecycle owner observes `Tunnel.wait`,
performs the actual RST_STREAM request, and bounds cancellation of a faulty
tunnel implementation before `ByteStream.retire` joins that exact owner. -/
def ofTunnel (tunnel : Http2.ExtendedConnect.Tunnel) : IO ByteStream := do
  let abort ← IO.Promise.new
  let owner ← Async.toIO (lifecycleOwner tunnel abort.result?)
  pure {
    version := .http2
    recvImpl := fun _ => recv tunnel
    sendImpl := send tunnel
    finishSendImpl := fun _ => finishSend tunnel abort.result?
    abortImpl := abort.resolve ()
    retireImpl := fun _ => Async.ofAsyncTask owner
  }

end Ws.Transport.Http2
