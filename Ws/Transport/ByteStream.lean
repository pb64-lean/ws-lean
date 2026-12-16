module

public import Std.Async

public section

namespace Ws.Transport

open Std.Async

/-- The HTTP mapping that owns a WebSocket byte stream. -/
inductive Version where
  | http1
  | http2
  deriving Inhabited, Repr, BEq, DecidableEq

/-- Transport failures are kept independent of protocol errors so callers can
preserve the reason a connection ended without parsing exception text. -/
inductive FailureKind where
  | io
  | closed
  | cancelled
  | reset
  | protocol
  deriving Inhabited, Repr, BEq, DecidableEq

structure Failure where
  kind : FailureKind
  message : String
  code : Option Nat := none
  deriving Inhabited, Repr, BEq, DecidableEq

namespace Failure

def io (operation : String) (error : IO.Error) : Failure :=
  { kind := .io, message := s!"{operation}: {error}" }

def closed (message : String := "transport is closed") : Failure :=
  { kind := .closed, message }

def cancelled (message : String := "transport was cancelled") : Failure :=
  { kind := .cancelled, message }

def reset (code : Nat) (message : String) : Failure :=
  { kind := .reset, message, code := some code }

def protocol (message : String) : Failure :=
  { kind := .protocol, message }

end Failure

/-- A half-close callback and its helpers run on one dedicated IO thread.
Wait for tasks or promises here. Lifting a composed `Async` action would
resume its own continuations on the shared worker pool. -/
@[expose] def FinishIO := IO
  deriving Monad, MonadFinally, MonadExcept IO.Error

instance : MonadLift IO FinishIO where
  monadLift := id

def FinishIO.awaitTask (task : Task α) : FinishIO α :=
  IO.wait task

def FinishIO.awaitPromise? (promise : IO.Promise α) : FinishIO (Option α) :=
  awaitTask promise.result?

/-- A single ordered, reliable byte stream.  Implementations must serialize
concurrent writes or reject them; a successful `send` means the bytes have
reached the underlying transport writer, not merely an unbounded staging
queue.  Exactly one task may call `recv?` at a time. -/
structure ByteStream where
  version : Version
  /-- `Connection.start` reads buffered input eagerly. Suspend asynchronously
  when no input is ready so startup never waits for the peer. -/
  recvImpl : Unit → Async (Except Failure (Option ByteArray))
  /-- Initiation must be nonblocking. Until the first asynchronous suspension
  or immediate completion, never wait for the peer or for `retireImpl`.
  `Connection` holds its write gate until `Async.toIO` returns the task, making
  initiation atomic with retirement. Put any blocking I/O or wait in that
  task so retirement can immediately wake an in-flight write. -/
  sendImpl : ByteArray → Async (Except Failure Unit)
  /-- Run the half-close on the dedicated `FinishIO` thread. -/
  finishSendImpl : Unit → FinishIO (Except Failure Unit)
  /-- Request cancellation promptly and idempotently without blocking. -/
  abortImpl : IO Unit
  retireImpl : Unit → Async Unit

namespace ByteStream

partial def recv? (stream : ByteStream) : Async (Except Failure (Option ByteArray)) := do
  match ← stream.recvImpl () with
  | .ok (some bytes) =>
      if bytes.isEmpty then recv? stream else pure (.ok (some bytes))
  | result => pure result

def send (stream : ByteStream) (bytes : ByteArray) : Async (Except Failure Unit) :=
  if bytes.isEmpty then pure (.ok ()) else stream.sendImpl bytes

/-- Gracefully half-close this stream's local send direction.  The operation is
idempotent. -/
def finishSend (stream : ByteStream) : Async (Except Failure Unit) := do
  Async.ofAsyncTask (← IO.asTask (prio := .dedicated) (stream.finishSendImpl ()))

/-- Request prompt, idempotent cancellation.  This never waits for a peer. -/
def abort (stream : ByteStream) : IO Unit :=
  stream.abortImpl

/-- Retire resources after graceful completion or `abort`. The connection
owner retains and joins this exact action. A write queued by `finishSend`
can still fail during retirement, in which case this action throws an IO
error. Implementations must not launch detached teardown from `abortImpl`. -/
def retire (stream : ByteStream) : Async Unit :=
  stream.retireImpl ()

end ByteStream

end Ws.Transport
