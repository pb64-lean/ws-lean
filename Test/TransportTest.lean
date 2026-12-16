module

import Std.Async.TCP
import Ws.Transport.Http1
import Ws.Transport.Http2
import all Ws.Transport.Plain

open Std
open Std.Async
open Std.Net
open Ws

def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def takeTransport (label : String) (result : Except Transport.Failure α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {error.message}")

def waitTaskWithin (task : AsyncTask α) (timeoutMs : Nat) : Async Bool := do
  let mut finished ← IO.hasFinished task
  for _ in [0:timeoutMs] do
    if finished then break
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)
    finished ← IO.hasFinished task
  pure finished

def byteStreamNormalizationTest : IO Unit := Async.block do
  let sends ← IO.mkRef (0 : Nat)
  let receives ← IO.mkRef (#[ByteArray.empty, "payload".toUTF8] : Array ByteArray)
  let stream : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => do
      let chunks ← receives.get
      match chunks[0]? with
      | none => pure (.ok none)
      | some bytes =>
          receives.set (chunks.extract 1 chunks.size)
          pure (.ok (some bytes))
    sendImpl := fun _ => do sends.modify (· + 1); pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := pure ()
    retireImpl := fun _ => pure ()
  }
  takeTransport "empty send" (← stream.send ByteArray.empty)
  expect ((← sends.get) == 0) "empty ByteStream.send reached the transport"
  let bytes? ← takeTransport "normalized receive" (← stream.recv?)
  expect (bytes? == some "payload".toUTF8) "ByteStream.recv? exposed an empty chunk"

def initialInboundLifecycleTest : IO Unit := Async.block do
  let aborted ← IO.mkRef false
  let retired ← IO.mkRef false
  let underlying : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => pure (.ok (some "underlying".toUTF8))
    sendImpl := fun _ => pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := aborted.set true
    retireImpl := fun _ => retired.set true
  }
  let wrapped ← Transport.Http1.withInitialInbound underlying "initial".toUTF8
  let first ← takeTransport "initial receive" (← wrapped.recv?)
  let second ← takeTransport "underlying receive" (← wrapped.recv?)
  expect (first == some "initial".toUTF8 && second == some "underlying".toUTF8)
    "HTTP/1 upgraded stream did not preserve exact coalesced-byte order"

  let cancelled ← Transport.Http1.withInitialInbound underlying "discard me".toUTF8
  cancelled.abort
  let afterAbort ← takeTransport "receive after wrapper abort" (← cancelled.recv?)
  expect (afterAbort == some "underlying".toUTF8)
    "HTTP/1 wrapper retained coalesced bytes after abort"
  cancelled.retire
  expect (← aborted.get) "HTTP/1 wrapper did not forward abort"
  expect (← retired.get) "HTTP/1 wrapper did not forward retirement"

def tunnelFrom (waitImpl cancelImpl : Async Unit) : Http2.ExtendedConnect.Tunnel := {
  sendBytesImpl := fun _ => pure (.ok ())
  recvBytesImpl := pure (.ok none)
  closeSendImpl := pure (.ok ())
  cancelImpl
  waitImpl := do waitImpl; pure (.ok ())
}

def cleanHttp2LifecycleTest : IO Unit := Async.block do
  let ended ← IO.Promise.new
  let cancelCount ← IO.mkRef (0 : Nat)
  let tunnel := tunnelFrom
    (do discard <| Async.ofTask ended.result?)
    (cancelCount.modify (· + 1))
  let stream ← Transport.Http2.ofTunnel tunnel
  ended.resolve ()
  stream.retire
  expect ((← cancelCount.get) == 0) "clean HTTP/2 retirement sent RST_STREAM"

def faultyHttp2LifecycleTest : IO Unit := Async.block do
  let neverWait : IO.Promise Unit ← IO.Promise.new
  let neverCancel : IO.Promise Unit ← IO.Promise.new
  let closing ← IO.Promise.new
  let stalled : IO.Promise Unit ← IO.Promise.new
  let cancelCount ← IO.mkRef (0 : Nat)
  let tunnel := tunnelFrom
    (do discard <| Async.ofTask neverWait.result?)
    (do
      cancelCount.modify (· + 1)
      discard <| Async.ofTask neverCancel.result?)
  let stream ← Transport.Http2.ofTunnel { tunnel with closeSendImpl := do
    closing.resolve ()
    discard <| Async.ofTask stalled.result?
    pure (.ok ()) }
  let finish ← Async.toIO stream.finishSend
  try
    expect (← waitTaskWithin (AsyncTask.ofPurePromise closing) 400) "END_STREAM was not attempted"
    stream.abort
    stream.abort
    expect (← waitTaskWithin finish 400) "HTTP/2 abort did not release the END_STREAM wait"
    expect ((← Async.ofAsyncTask finish) matches .error { kind := .cancelled, .. })
      "stalled HTTP/2 finish succeeded after abort"
    let retirement ← Async.toIO stream.retire
    expect (← waitTaskWithin retirement 400)
      "faulty HTTP/2 cancel/wait made ByteStream.retire unbounded"
    try Async.ofAsyncTask retirement catch _ => pure ()
    expect ((← cancelCount.get) == 1) "sticky HTTP/2 abort must cancel the tunnel exactly once"
  finally
    -- Keep all three promises alive and pending through retirement.
    stalled.resolve ()
    neverWait.resolve ()
    neverCancel.resolve ()

def peerResetPropagationTest : IO Unit := Async.block do
  let reset := Http2.Error.stream 1 .cancel "peer reset the WebSocket tunnel"
  let tunnel : Http2.ExtendedConnect.Tunnel := {
    sendBytesImpl := fun _ => pure (.error reset)
    recvBytesImpl := pure (.error reset)
    closeSendImpl := pure (.error reset)
    cancelImpl := pure ()
    waitImpl := pure (.error reset)
  }
  let stream ← Transport.Http2.ofTunnel tunnel
  match ← stream.recv? with
  | .error error =>
      expect (error.kind == .reset && error.code == some Http2.ErrorCode.cancel.toNat)
        "peer RST_STREAM(CANCEL) was misreported as local cancellation"
  | .ok _ => throw (IO.userError "peer RST_STREAM(CANCEL) was not propagated")
  let .error error ← stream.finishSend
    | throw (IO.userError "HTTP/2 finish ignored the peer reset")
  expect (error == Transport.Failure.reset reset.code.toNat reset.message)
    "HTTP/2 finish lost the peer reset"
  let failure? ← try stream.retire; pure none catch error => pure (some error)
  expect (failure?.any fun error => (toString error).contains reset.message)
    "HTTP/2 retirement lost the peer reset"

def loopback : IO (TCP.Socket.Client × TCP.Socket.Client) := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 })
  listener.listen 8
  let address ← listener.getSockName
  let accepted ← Async.toIO listener.accept
  let client ← TCP.Socket.Client.mk
  Async.block (client.connect address)
  let server ← Async.block (Async.ofAsyncTask accepted)
  pure (client, server)

def plainTransportTest : IO Unit := do
  let (client, peer) ← loopback
  let stream ← Transport.Plain.ofSocket client { readSize := 0 }
  Async.block do
    let peerRead ← Async.toIO (peer.recv? 16)
    takeTransport "plain send" (← stream.send "plain".toUTF8)
    let received ← Async.ofAsyncTask peerRead
    expect (received == some "plain".toUTF8)
      "plaintext adapter acknowledged bytes before the socket writer completed"

    let receive ← Async.toIO stream.recv?
    stream.abort
    expect (← waitTaskWithin receive 100) "plaintext abort did not wake a pending receive"
    match ← Async.ofAsyncTask receive with
    | .error error => expect (error.kind == .cancelled) "plaintext abort returned wrong failure"
    | .ok _ => throw (IO.userError "plaintext receive succeeded after abort")
    stream.retire
    stream.retire
    try peer.shutdown catch _ => pure ()

def plainFinishIdempotencyTest : IO Unit := do
  let (client, peer) ← loopback
  let stream ← Transport.Plain.ofSocket client
  Async.block do
    let first ← Async.toIO stream.finishSend
    let second ← Async.toIO stream.finishSend
    takeTransport "first plain finish" (← Async.ofAsyncTask first)
    takeTransport "concurrent idempotent plain finish" (← Async.ofAsyncTask second)
    stream.retire
    try peer.shutdown catch _ => pure ()

open Transport.Plain in
def plainAbortBeforeFinishEnqueueTest : IO Unit := Async.block do
  let state ← Std.Mutex.new ({} : SendState)
  let requests ← Std.CloseableChannel.new (α := WriteRequest) (some 1)
  -- Hold the only slot so the elected caller suspends between claim and enqueue.
  expect (← requests.trySend { operation := .send ByteArray.empty, completion := ← IO.Promise.new })
    "could not fill the writer channel"
  let finish := submit awaitReady state requests .finish
  let elected ← Async.toIO finish
  let joined ← Async.toIO finish
  expect (!(← IO.hasFinished elected) && !(← IO.hasFinished joined))
    "finish callers did not wait for the pending shutdown"
  abortWriter state requests (AsyncTask.pure ())
  -- Release the pending sender to retry its enqueue on the closed channel.
  discard <| requests.tryRecv
  let .error first ← Async.ofAsyncTask elected
    | throw (IO.userError "elected finish succeeded after abort")
  let .error second ← Async.ofAsyncTask joined
    | throw (IO.userError "joined finish succeeded after abort")
  let .error retry ← finish
    | throw (IO.userError "retried finish succeeded after abort")
  expect (first.kind == .cancelled && second == first && retry == first)
    "abort before enqueue gave finish callers different failures"

open Transport.Plain in
def plainAbortDequeuedWriteTest : IO Unit := do
  let (client, peer) ← loopback
  let state ← Std.Mutex.new ({} : SendState)
  let requests ← Std.CloseableChannel.new (some 1)
  let dequeued ← IO.Promise.new
  let resume ← IO.Promise.new
  Async.block do
    -- Suspend the retained writer after dequeue, before native submission.
    let writer ← Async.toIO do
      let some request ← recvReady requests
        | throw (IO.userError "missing opening write")
      dequeued.resolve ()
      discard <| Async.ofTask resume.result?
      let result ← write client state request.operation
      completeWrite state request result
      expect (result matches .error { kind := .cancelled, .. })
        "resumed writer did not observe abort"
    let caller ← Async.toIO (submit awaitReady state requests (.send "HTTP/1.1 101\r\n\r\n".toUTF8))
    discard <| Async.ofTask dequeued.result?
    abortWriter state requests writer
    resume.resolve ()
    expect ((← Async.ofAsyncTask caller) matches .error { kind := .cancelled, .. })
      "aborted opening write was acknowledged"
    Async.ofAsyncTask writer
    retire client state requests writer {}
    expect (← peer.recv? 64).isNone "aborted opening response reached the peer"
    try peer.shutdown catch _ => pure ()

def plainFinishFailureTest : IO Unit := do
  let (client, peer) ← loopback
  -- The native socket rejects a second shutdown even after the first settled.
  Async.block client.shutdown
  let stream ← Transport.Plain.ofSocket client
  Async.block do
    let .error first ← stream.finishSend
      | throw (IO.userError "duplicate native shutdown succeeded")
    expect (first.kind == .io) "failed shutdown lost the socket error"
    for _ in [:2] do
      let .error retry ← stream.finishSend
        | throw (IO.userError "failed plaintext finish became a success")
      expect (retry == first) "failed plaintext finish changed on retry"
      let failure? ← try stream.retire; pure none catch error => pure (some error)
      expect (failure?.any fun error => first.message.contains (toString error))
        "retirement lost the original plaintext shutdown error"
    try peer.shutdown catch _ => pure ()

def plainRegistrationKeepsExistingReadTest : IO Unit := do
  let (client, peer) ← loopback
  let stream ← Transport.Plain.ofSocket client
  Async.block do
    let owner ← Async.toIO (client.recv? 1)
    try
      let competing ← Async.toIO stream.recv?
      expect (← waitTaskWithin competing 1000) "competing receive did not return a registration error"
      match ← Async.ofAsyncTask competing with
      | .error error => expect (error.kind == .io) "competing receive lost the native error"
      | .ok _ => throw (IO.userError "two reads acquired the same socket")
      let byte := ByteArray.mk #[42]
      peer.send byte
      expect (← waitTaskWithin owner 1000) "the existing read did not settle"
      expect ((← Async.ofAsyncTask owner) == some byte)
        "failed Plain registration cancelled the existing read"
    finally
      client.native.cancelRecv
      stream.abort
      stream.retire
      try peer.shutdown catch _ => pure ()

def retirePlainConnection (listener : TCP.Socket.Server) (address : SocketAddress) : IO Unit := do
  let accepted ← Async.toIO listener.accept
  let client ← TCP.Socket.Client.mk
  Async.block (client.connect address)
  let peer ← Async.block (Async.ofAsyncTask accepted)
  let stream ← Transport.Plain.ofSocket client
  Async.block do
    takeTransport "clean plain finish" (← stream.finishSend)
    let eof ← peer.recv? 16
    expect eof.isNone "plain peer did not observe the finished send direction"
    stream.retire
    try peer.shutdown catch _ => pure ()

def processFdCount? : IO (Option Nat) := do
  try
    pure (some (← (System.FilePath.mk "/proc/self/fd").readDir).size)
  catch _ => pure none

def repeatedPlainRetirementTest : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 })
  listener.listen 8
  let address ← listener.getSockName
  -- Warm lazy runtime descriptors before taking the comparison baseline.
  retirePlainConnection listener address
  let before? ← processFdCount?
  for _ in [0:32] do
    retirePlainConnection listener address
  IO.sleep 10
  match before?, ← processFdCount? with
  | some before, some after =>
      expect (after <= before + 2)
        s!"clean plaintext retirement retained descriptors: {before} -> {after}"
  | _, _ => pure ()

public def main : IO Unit := do
  byteStreamNormalizationTest
  initialInboundLifecycleTest
  cleanHttp2LifecycleTest
  faultyHttp2LifecycleTest
  peerResetPropagationTest
  plainTransportTest
  plainFinishIdempotencyTest
  plainAbortBeforeFinishEnqueueTest
  plainAbortDequeuedWriteTest
  plainFinishFailureTest
  plainRegistrationKeepsExistingReadTest
  repeatedPlainRetirementTest
  IO.println "transport lifecycle tests passed"
