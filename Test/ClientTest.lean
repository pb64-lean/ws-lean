module

import all Ws.Client

open Std.Async
open Ws

def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def testEndpoint : IO Endpoint :=
  match Endpoint.parse "ws://no-network.invalid/socket" with
  | .ok endpoint => pure endpoint
  | .error error => throw (IO.userError error.message)

def cancelledConnect (config : Client.Config) : IO Client.Error := do
  let cancellation ← Std.CancellationToken.new
  cancellation.cancel
  let startedAt ← IO.monoMsNow
  let result ← Async.block (Client.connectAsyncWithCancellation config cancellation)
  let elapsed := (← IO.monoMsNow) - startedAt
  expect (elapsed < 200) "pre-cancelled connect performed opening work"
  match result with
  | .error error => pure error
  | .ok connected =>
      Connection.requestAbort connected.connection
      throw (IO.userError "pre-cancelled connect unexpectedly succeeded")

def cancellationPreflightTests : IO Unit := do
  let endpoint ← testEndpoint
  let error ← cancelledConnect { endpoint }
  expect (error.kind == .cancelled) "pre-cancelled connect returned the wrong error"

  let error ← cancelledConnect {
    endpoint,
    compression? := some { clientMaxWindowBits := .any }
  }
  expect (error.kind == .cancelled) "unvalued client_max_window_bits offer was rejected"

  let error ← cancelledConnect {
    endpoint,
    compression? := some { clientMaxWindowBits := .atMost 9 }
  }
  expect (error.kind == .cancelled) "9-bit client_max_window_bits offer was rejected"

  let cancellation ← Std.CancellationToken.new
  cancellation.cancel
  match ← Async.block (Client.connectAsyncWithCancellation {
      endpoint,
      compression? := some { clientMaxWindowBits := .atMost 8 }
    } cancellation) with
  | .error error =>
      expect (error.kind == .invalidArgument)
        "unsupported 8-bit compressor offer returned the wrong error"
  | .ok connected =>
      Connection.requestAbort connected.connection
      throw (IO.userError "unsupported 8-bit compressor offer succeeded")

def invalidConfigTests : IO Unit := do
  let endpoint ← testEndpoint
  match ← Client.connect { endpoint, openingTimeoutMs := 0 } with
  | .error error => expect (error.kind == .invalidArgument) "zero deadline was accepted"
  | .ok connected =>
      Connection.requestAbort connected.connection
      throw (IO.userError "zero deadline connected")
  match ← Client.connect {
      endpoint, connection := { incomingCapacity := 0 }
    } with
  | .error error =>
      expect (error.kind == .invalidArgument) "zero incoming capacity was accepted"
  | .ok connected =>
      Connection.requestAbort connected.connection
      throw (IO.userError "zero incoming capacity connected")

private def upgradePeer (inbound : Std.CloseableChannel ByteArray)
    (retired : IO.Ref Bool) : IO Transport.ByteStream := do
  let upgraded ← IO.mkRef false
  pure {
    version := .http1
    recvImpl := fun _ => do pure (.ok (← await (← inbound.recv)))
    sendImpl := fun bytes => do
      if ← upgraded.get then return .ok ()
      let .ok (.done head _) := Handshake.Http1.Parser.request.feed bytes
        | throw (IO.userError "missing HTTP/1 Upgrade request")
      let .ok request := Handshake.Http1.validateClientRequest head
        | throw (IO.userError "invalid HTTP/1 Upgrade request")
      let .ok response := Handshake.Http1.buildServerResponse request {}
        | throw (IO.userError "cannot build 101 response")
      upgraded.set true
      discard <| await (← inbound.send (response ++ ByteArray.mk #[0x81, 1, 65]))
      pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := discard <| inbound.close.toBaseIO
    retireImpl := fun _ => retired.set true
  }

private def unwrappedUpgradeTest : IO Unit := Async.block do
  let endpoint ← testEndpoint
  let inbound ← Std.CloseableChannel.new
  let retired ← IO.mkRef false
  let stream ← upgradePeer inbound retired
  let opening : Client.Opening := {
    deadlineMs := (← IO.monoMsNow) + 2000
    cancellation := ← Std.CancellationToken.new
    upgrading := ← IO.mkRef none
  }
  let .ok connected ← Client.openHttp1 stream { endpoint } opening
    | throw (IO.userError "in-memory HTTP/1 Upgrade failed")
  try
    expect (← opening.upgrading.get).isNone "opening retained the upgraded transport"
    -- Poison the opening token while the established reader is idle. Neither
    -- its next receive nor a write may consult that token after the 101.
    discard <| Http2.CancellationToken.cancel opening.cancellation
    expect (← Connection.sendText connected.connection "still open").isOk
      "runtime send used the opening cancellation wrapper"
    discard <| await (← inbound.send (ByteArray.mk #[0x81, 1, 66]))
    for text in ["A", "B"] do
      let .ok (some (.message message)) ← Connection.receive connected.connection
        | throw (IO.userError "runtime receive used the opening cancellation wrapper")
      expect (message.data == text.toUTF8) "post-101 bytes were lost or reordered"
  finally
    Connection.requestAbort connected.connection
    discard <| Connection.wait connected.connection
  expect (← retired.get) "upgraded stream was not retired"

private def cancelledOpeningTest : IO Unit := Async.block do
  let endpoint ← testEndpoint
  let caller ← Std.CancellationToken.new
  let retired ← IO.mkRef false
  let stream ← upgradePeer (← Std.CloseableChannel.new) retired
  let result ← Client.withOpeningTimeout 2000 (some caller) fun opening => do
    let result ← Client.openHttp1 stream { endpoint } opening
    -- Cancel after the runtime starts but before committing its result.
    if result.isOk then caller.cancel
    pure result
  expect (result matches .cancelled) "cancelled client opening committed a ready result"
  expect (← retired.get) "cancelled opening leaked the losing connection"

private def interruptedUpgradeTest : IO Unit := Async.block do
  let endpoint ← testEndpoint
  let caller ← Std.CancellationToken.new
  let stopped ← IO.Promise.new
  let retired ← IO.mkRef false
  let stream : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => do
      caller.cancel
      discard <| Async.ofTask stopped.result?
      pure (.error (Transport.Failure.cancelled "opening stopped"))
    sendImpl := fun _ => pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := stopped.resolve ()
    retireImpl := fun _ => retired.set true
  }
  let result ← Client.withOpeningTimeout 2000 (some caller) (Client.openHttp1 stream { endpoint } ·)
  expect (result matches .cancelled) "cancellation failed to interrupt Upgrade"
  expect ((← stopped.isResolved) && (← retired.get)) "blocked Upgrade escaped retirement"

private def expiredOpeningTest : IO Unit := Async.block do
  let result ← Client.withOpeningTimeout 10 none fun _ => do
    IO.sleep 50
    pure (.error { kind := .handshake, message := "late result" })
  expect (result matches .expired) "opening committed a result past its absolute deadline"

private def queuedAttemptTest : IO Unit := do
  let release : IO.Promise Unit ← IO.Promise.new
  let active ← Std.CancellationToken.new
  let cancelled ← Std.CancellationToken.new
  let first ← Async.toIO <| Client.withAttempt "shared" active do
    discard <| Async.ofTask release.result?
  let second ← Async.toIO <| Client.withAttempt "shared" cancelled (pure ())
  let third ← Async.toIO <| Client.withAttempt "shared" active (pure ())
  try
    cancelled.cancel
    expect (← Async.block (Ws.Internal.waitTaskWithin second 250))
      "cancellation did not wake a queued attempt"
    expect (!(← IO.wait second).isOk && !(← IO.hasFinished third))
      "a queued attempt bypassed the active lease"
  finally
    release.resolve ()
  AsyncTask.block first
  expect (← Async.block (Ws.Internal.waitTaskWithin third 250))
    "releasing the attempt lease did not wake the next caller"
  AsyncTask.block third

private inductive RetirementFailure where
  | reset
  | waiter
  | parent
  | resetAndParent

private def http2RetirementTest : IO Unit := Async.block do
  for failed in [RetirementFailure.reset, .waiter, .parent, .resetAndParent] do
    let finished ← IO.Promise.new
    let waited ← IO.mkRef false
    let parentClosed ← IO.mkRef false
    let reason := match failed with
      | .reset | .resetAndParent => "peer reset after END_STREAM"
      | .waiter => "tunnel waiter failed"
      | .parent => "parent close failed"
    let tunnel : Http2.ExtendedConnect.Tunnel := {
      sendBytesImpl := fun _ => pure (.ok ())
      recvBytesImpl := pure (.ok (some (ByteArray.mk #[0x88, 0])))
      closeSendImpl := do
        finished.resolve ()
        pure (.ok ())
      cancelImpl := pure ()
      waitImpl := do
        discard <| Async.ofTask finished.result?
        waited.set true
        match failed with
        | .reset | .resetAndParent => pure (.error (Http2.Error.stream 1 .cancel reason))
        | .waiter => throw (IO.userError reason)
        | .parent => pure (.ok ())
    }
    let stream := Client.ownHttp2Connection (← Transport.Http2.ofTunnel tunnel) do
      expect (← waited.get) "HTTP/2 client closed the parent before tunnel settlement"
      parentClosed.set true
      if failed matches .parent | .resetAndParent then throw (IO.userError "parent close failed")
    let .ok connection ← Connection.start .client stream
      | throw (IO.userError "could not start HTTP/2 retirement test")
    let termination ← Connection.wait connection
    expect (← finished.isResolved) "HTTP/2 closeSend did not succeed"
    expect (← parentClosed.get) "HTTP/2 tunnel failure leaked the parent"
    expect (termination.kind == .transportError && termination.detail?.any (·.contains reason))
      s!"lost retirement failure after successful closeSend: {reason}"

public def main : IO Unit := do
  cancellationPreflightTests
  invalidConfigTests
  unwrappedUpgradeTest
  cancelledOpeningTest
  interruptedUpgradeTest
  expiredOpeningTest
  queuedAttemptTest
  http2RetirementTest
  IO.println "client opening tests passed"
