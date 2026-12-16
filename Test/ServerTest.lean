import Ws.Server

open Std.Async
open Ws

def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

partial def awaitFinished (task : Task α) (remainingMs : Nat) : Async Bool := do
  if ← IO.hasFinished task then
    pure true
  else if remainingMs == 0 then
    pure false
  else
    let slice := min remainingMs 5
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat slice)
    awaitFinished task (remainingMs - slice)

def takeHandler (result : Except Server.Error Http2.ExtendedConnect.Handler) :
    IO Http2.ExtendedConnect.Handler :=
  match result with
  | .ok handler => pure handler
  | .error error => throw (IO.userError error.message)

structure MemoryStream where
  stream : Transport.ByteStream
  writes : IO.Ref (Array ByteArray)
  aborts : IO.Ref Nat
  retirements : IO.Ref Nat

def memoryStream (input? : Option ByteArray) : IO MemoryStream := do
  let input ← IO.mkRef input?
  let writes ← IO.mkRef #[]
  let aborts ← IO.mkRef 0
  let retirements ← IO.mkRef 0
  let stream : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => do
      let value ← input.modifyGet fun value => (value, none)
      pure (.ok value)
    sendImpl := fun bytes => do
      writes.modify (fun values => values.push bytes)
      pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := aborts.modify (fun count => count + 1)
    retireImpl := fun _ => retirements.modify (fun count => count + 1)
  }
  pure { stream, writes, aborts, retirements }

def stalledStream : IO MemoryStream := do
  let never : IO.Promise Unit ← IO.Promise.new
  let writes ← IO.mkRef #[]
  let aborts ← IO.mkRef 0
  let retirements ← IO.mkRef 0
  let stream : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => do
      discard <| Async.ofTask never.result?
      pure (.ok none)
    sendImpl := fun bytes => do
      writes.modify (fun values => values.push bytes)
      pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := aborts.modify (fun count => count + 1)
    retireImpl := fun _ => retirements.modify (fun count => count + 1)
  }
  pure { stream, writes, aborts, retirements }

def requestWire (versionFields : String) : ByteArray :=
  ("GET /chat HTTP/1.1\r\n" ++
   "Host: example.test\r\n" ++
   "Upgrade: websocket\r\n" ++
   "Connection: Upgrade\r\n" ++
   "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n" ++
   versionFields ++ "\r\n").toUTF8

def rejectionText (stream : MemoryStream) : IO String := do
  let writes ← stream.writes.get
  expect (writes.size == 1) "server did not emit exactly one HTTP/1 rejection"
  let some text := Header.asciiString? writes[0]!
    | throw (IO.userError "HTTP/1 rejection was not ASCII")
  pure text

def hasVersionAdvertisement (text : String) : Bool :=
  (text.splitOn "\r\n").contains "sec-websocket-version: 13"

def runHttp1VersionCase (label versionFields : String) (advertise : Bool) : IO Unit := do
  let transport ← memoryStream (some (requestWire versionFields))
  let policyCalled ← IO.mkRef false
  let policy : Server.Policy := fun _ => do
    policyCalled.set true
    pure (.reject {})
  let result ← Async.block <| Server.handleHttp1 transport.stream policy (fun _ => pure ()) {
    openingTimeoutMs := 200, openingWriteTimeoutMs := 100, retirementTimeoutMs := 20
  }
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"{label}: malformed version request was accepted")
  expect (!(← policyCalled.get)) s!"{label}: invalid request reached policy"
  let text ← rejectionText transport
  expect (text.startsWith "HTTP/1.1 400 ") s!"{label}: rejection was not status 400"
  expect (hasVersionAdvertisement text == advertise)
    s!"{label}: Sec-WebSocket-Version advertisement mismatch"

def http1VersionTests : IO Unit := do
  runHttp1VersionCase "unsupported decimal"
    "Sec-WebSocket-Version: 12\r\n" true
  runHttp1VersionCase "zero version"
    "Sec-WebSocket-Version: 0\r\n" true
  runHttp1VersionCase "missing version" "" false
  runHttp1VersionCase "empty version"
    "Sec-WebSocket-Version:\r\n" false
  runHttp1VersionCase "malformed version"
    "Sec-WebSocket-Version: twelve\r\n" false
  runHttp1VersionCase "comma version list"
    "Sec-WebSocket-Version: 12, 13\r\n" false
  runHttp1VersionCase "leading-zero version"
    "Sec-WebSocket-Version: 012\r\n" false
  runHttp1VersionCase "out-of-grammar version"
    "Sec-WebSocket-Version: 300\r\n" false
  runHttp1VersionCase "duplicate version"
    ("Sec-WebSocket-Version: 12\r\n" ++
     "Sec-WebSocket-Version: 13\r\n") false

def h2Request (headers : Http2.Headers) : Http2.ExtendedConnect.Request := {
  protocol := "websocket"
  scheme := "http"
  authority := "example.test"
  path := "/chat"
  headers
}

def runHttp2VersionCase (label : String) (headers : Http2.Headers)
    (advertise : Bool) : IO Unit := do
  let policyCalled ← IO.mkRef false
  let handler ← takeHandler <| Server.extendedConnectHandler
    (fun _ => do policyCalled.set true; pure (.reject {})) (fun _ => pure ())
  match ← Async.block (handler (h2Request headers)) with
  | .accept _ => throw (IO.userError s!"{label}: malformed HTTP/2 version was accepted")
  | .reject rejection =>
      expect (rejection.status == 400) s!"{label}: HTTP/2 rejection was not 400"
      let advertised := rejection.headers.getAll "sec-websocket-version"
      expect ((advertised == #["13"]) == advertise)
        s!"{label}: HTTP/2 version advertisement mismatch"
  expect (!(← policyCalled.get)) s!"{label}: invalid HTTP/2 request reached policy"

def http2VersionTests : IO Unit := do
  runHttp2VersionCase "H2 unsupported decimal"
    (Http2.Headers.singleton "sec-websocket-version" "12") true
  runHttp2VersionCase "H2 missing" Http2.Headers.empty false
  runHttp2VersionCase "H2 empty"
    (Http2.Headers.singleton "sec-websocket-version" "") false
  runHttp2VersionCase "H2 malformed"
    (Http2.Headers.singleton "sec-websocket-version" "twelve") false
  runHttp2VersionCase "H2 comma list"
    (Http2.Headers.singleton "sec-websocket-version" "12, 13") false
  runHttp2VersionCase "H2 leading zero"
    (Http2.Headers.singleton "sec-websocket-version" "012") false
  runHttp2VersionCase "H2 out of grammar"
    (Http2.Headers.singleton "sec-websocket-version" "300") false
  runHttp2VersionCase "H2 duplicate" #[
    { name := "sec-websocket-version", value := "12" },
    { name := "sec-websocket-version", value := "13" }
  ] false

def http2RejectionOctetsTest : IO Unit := do
  let rawValue := ByteArray.mk #[0x80, 0xff]
  let extraHeaders ← match Ws.Headers.empty.insertBytes "x-reason" rawValue with
    | .ok headers => pure headers
    | .error error => throw (IO.userError error.message)
  let handler ← takeHandler <| Server.extendedConnectHandler
    (fun _ => pure (.reject { status := 429, extraHeaders })) (fun _ => pure ())
  match ← Async.block (handler (h2Request
      (Http2.Headers.singleton "sec-websocket-version" "13"))) with
  | .accept _ => throw (IO.userError "HTTP/2 obs-text rejection was accepted")
  | .reject rejection =>
      expect (rejection.status == 429)
        "HTTP/2 obs-text rejection changed the policy-selected status"
      expect (rejection.headers.getAllOctets "x-reason" == #[rawValue])
        "HTTP/2 rejection changed invalid UTF-8 field octets"

def http2RejectionHeaderTests : IO Unit := do
  let request := h2Request (Http2.Headers.singleton "sec-websocket-version" "13")
  for (name, value) in [
      ("Keep-Alive", "timeout=5"), ("Proxy-Connection", "keep-alive"),
      ("Connection", "close"), ("Transfer-Encoding", "chunked"), ("Upgrade", "websocket"),
      ("TE", "gzip"), ("TE", "trailers")] do
    let extraHeaders ← match Ws.Headers.empty.insert name value with
      | .ok headers => pure headers
      | .error error => throw (IO.userError error.message)
    let handler ← takeHandler <| Server.extendedConnectHandler
      (fun _ => pure (.reject { status := 403, extraHeaders })) (fun _ => pure ())
    match ← Async.block (handler request) with
    | .accept _ => throw (IO.userError s!"HTTP/2 rejection with {name} was accepted")
    | .reject rejection =>
        expect (rejection.status == 500 && rejection.headers.isEmpty)
          s!"invalid HTTP/2 rejection field {name} with value {value} did not yield an empty 500"

def blockingOpeningTest (label : String) (blockRead := false) (suspendPolicy := false)
    (suspendCleanup := false) : IO Unit := do
  let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
  let entered ← IO.mkRef false
  let settled : IO.Promise Unit ← IO.Promise.new
  let retired : IO.Promise Unit ← IO.Promise.new
  let reports ← IO.mkRef (#[] : Array (Server.ErrorKind × Nat))
  let block : IO Unit := do
    entered.set true
    IO.sleep 200
    settled.resolve ()
  let stream := { transport.stream with
    recvImpl := fun _ => do
      if blockRead then block
      transport.stream.recv?
    retireImpl := fun _ => do
      transport.stream.retire
      -- Even an already completed task queues its Async continuation behind
      -- the resumed policy on a single worker.
      if suspendCleanup then discard <| Async.ofTask (Task.pure ())
      retired.resolve () }
  let policy : Server.Policy := fun _ => do
    if suspendPolicy then Std.Async.sleep 1
    unless blockRead do block
    pure (.accept {})
  let start ← IO.monoMsNow
  let result ← Async.block <| Server.handleHttp1 stream policy (fun _ => pure ()) {
    openingTimeoutMs := 20
    onError := fun error => do
      let delay := (← IO.monoMsNow) - start
      reports.modify (·.push (error.kind, delay))
  }
  let elapsed := (← IO.monoMsNow) - start
  expect (result matches .error { kind := .timeout, .. })
    s!"{label} escaped the opening deadline"
  let #[(.timeout, reported)] ← reports.get
    | throw (IO.userError s!"{label} did not report its opening timeout exactly once")
  if suspendCleanup then
    IO.println s!"HTTP/1 opening deadline 20 ms, onError {reported} ms, handler {elapsed} ms"
  let limit := if suspendCleanup then 30 else 100
  expect ((← entered.get) && !(← IO.hasFinished settled.result?) &&
      15 ≤ reported && reported ≤ elapsed && elapsed ≤ limit)
    s!"{label} delayed timeout (onError {reported} ms, handler {elapsed} ms)"
  expect ((← transport.aborts.get) == 1)
    s!"{label} timeout did not abort before handler completion"
  expect (← Async.block (awaitFinished settled.result? 500))
    s!"late {label} did not settle"
  expect ((← Async.block (awaitFinished retired.result? 500)) && (← transport.retirements.get) == 1)
    s!"{label} did not retire the transport exactly once"
  expect ((← reports.get).size == 1)
    s!"{label} reported an additional error after retirement"
  expect ((← transport.writes.get).isEmpty)
    s!"{label} committed a response after the deadline"

-- Only the stream owns this descriptor. Its shared lock is released on close,
-- independently of whether the transport's retirement callback ran.
private def lockedInput (stream : Transport.ByteStream) (path : System.FilePath) :
    IO Transport.ByteStream := do
  let input ← IO.FS.Handle.mk path .read
  input.lock (exclusive := false)
  return { stream with recvImpl := fun _ => do
    let bytes ← input.read 4096
    pure (.ok (if bytes.isEmpty then none else some bytes)) }

def stalledPolicyLifetimeTest : IO Unit := IO.FS.withTempFile fun probe path => do
  probe.write (requestWire "Sec-WebSocket-Version: 13\r\n" ++ "coalesced".toUTF8)
  probe.flush
  let transport ← memoryStream none
  let release : IO.Promise Unit ← IO.Promise.new
  let heldAtEntry ← IO.mkRef false
  let policy : Server.Policy := fun _ => do
    heldAtEntry.set (!(← probe.tryLock))
    discard <| Async.ofTask release.result?
    pure (.accept {})
  try
    let result ← Async.block <| Server.handleHttp1 (← lockedInput transport.stream path)
      policy (fun _ => pure ()) { openingTimeoutMs := 25 }
    expect ((← heldAtEntry.get) && (result matches .error { kind := .timeout, .. }))
      "HTTP/1 policy did not time out with the input descriptor open"
    -- Timeout hands retirement to a separate task. Keep policy suspended
    -- until the descriptor is actually available for an exclusive lock.
    for _ in [:100] do
      if (← transport.retirements.get) == 1 && (← probe.tryLock) then return
      IO.sleep 5
    expect ((← transport.retirements.get) == 1) "timed-out stream did not retire exactly once"
    throw (IO.userError "suspended HTTP/1 policy retained the retired stream descriptor")
  finally
    release.resolve ()

def openingDeadlineTests : IO Unit := do
  -- Each callback must leave the opening deadline enforceable even on one worker.
  blockingOpeningTest "synchronous policy"
  blockingOpeningTest "resumed policy" (suspendPolicy := true)
  blockingOpeningTest "resumed policy with suspended cleanup" (suspendPolicy := true)
    (suspendCleanup := true)
  blockingOpeningTest "synchronous transport read" (blockRead := true)

  let slowloris ← stalledStream
  let startedAt ← IO.monoMsNow
  let result ← Async.block <| Server.handleHttp1 slowloris.stream
    (fun _ => pure (.reject {})) (fun _ => pure ()) {
      openingTimeoutMs := 25, openingWriteTimeoutMs := 25, retirementTimeoutMs := 20
    }
  let elapsed := (← IO.monoMsNow) - startedAt
  match result with
  | .error error => expect (error.kind == .timeout) "slow request head returned the wrong error"
  | .ok _ => throw (IO.userError "slow request head escaped its opening deadline")
  expect (elapsed < 500) "slow request head teardown exceeded its bounded deadline"
  expect ((← slowloris.aborts.get) > 0) "slow request head did not abort its transport"

  let stalledPolicy : IO.Promise Unit ← IO.Promise.new
  let stalledPolicyFinished : IO.Promise Unit ← IO.Promise.new
  let h1Observed ← IO.mkRef (#[] : Array Server.ErrorKind)
  let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
  let startedAt ← IO.monoMsNow
  let result ← Async.block <| Server.handleHttp1 transport.stream
    (fun _ => do
      discard <| Async.ofTask stalledPolicy.result?
      discard <| stalledPolicyFinished.resolve ()
      pure (.accept {}))
    (fun _ => pure ()) {
      openingTimeoutMs := 25, openingWriteTimeoutMs := 25, retirementTimeoutMs := 20,
      onError := fun error => h1Observed.modify (fun kinds => kinds.push error.kind)
    }
  let elapsed := (← IO.monoMsNow) - startedAt
  match result with
  | .error error => expect (error.kind == .timeout) "stalled H1 policy returned the wrong error"
  | .ok _ => throw (IO.userError "stalled H1 policy escaped its opening deadline")
  expect (elapsed < 500) "stalled H1 policy teardown exceeded its bounded deadline"
  expect ((← transport.aborts.get) > 0) "stalled H1 policy did not abort its transport"
  expect ((← transport.writes.get).isEmpty)
    "stalled H1 policy wrote an HTTP response before late resolution"
  expect ((← h1Observed.get) == #[.timeout])
    "stalled H1 policy did not report exactly its opening timeout"
  discard <| stalledPolicy.resolve ()
  expect (← Async.block (awaitFinished stalledPolicyFinished.result? 100))
    "stalled H1 policy continuation did not settle after late resolution"
  Async.block <| Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 20)
  expect ((← transport.writes.get).isEmpty)
    "late H1 policy resolution wrote an HTTP response after handler return"
  expect ((← h1Observed.get) == #[.timeout])
    "late H1 policy resolution triggered another error callback"

  let stalledH2Policy : IO.Promise Unit ← IO.Promise.new
  let stalledH2PolicyFinished : IO.Promise Unit ← IO.Promise.new
  let observed ← IO.mkRef (#[] : Array Server.ErrorKind)
  let handler ← takeHandler <| Server.extendedConnectHandler
    (fun _ => do
      discard <| Async.ofTask stalledH2Policy.result?
      discard <| stalledH2PolicyFinished.resolve ()
      throw (IO.userError "late H2 policy failure"))
    (fun _ => pure ()) {
      openingTimeoutMs := 25,
      onError := fun error => observed.modify (fun kinds => kinds.push error.kind)
    }
  let startedAt ← IO.monoMsNow
  match ← Async.block (handler (h2Request
      (Http2.Headers.singleton "sec-websocket-version" "13"))) with
  | .accept _ => throw (IO.userError "stalled H2 policy was accepted")
  | .reject rejection =>
      expect (rejection.status == 503) "stalled H2 policy did not return status 503"
  let elapsed := (← IO.monoMsNow) - startedAt
  expect (elapsed < 500) "stalled H2 policy exceeded its bounded deadline"
  expect ((← observed.get) == #[.timeout])
    "stalled H2 policy did not report exactly its opening timeout"
  discard <| stalledH2Policy.resolve ()
  expect (← Async.block (awaitFinished stalledH2PolicyFinished.result? 100))
    "stalled H2 policy continuation did not settle after late resolution"
  Async.block <| Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 20)
  expect ((← observed.get) == #[.timeout])
    "late H2 policy resolution triggered another error callback"

-- Cancel the exact handle exposed by Async.toIO while policy is suspended.
def cancelPendingOpening (start : Server.Policy → Async α) : IO α := do
  let entered : IO.Promise Unit ← IO.Promise.new
  let release : IO.Promise Unit ← IO.Promise.new
  let task ← Async.toIO <| start fun _ => do
    entered.resolve ()
    discard <| Async.ofTask release.result?
    pure (.accept {})
  expect (← Async.block (awaitFinished entered.result? 500)) "opening did not reach policy"
  IO.cancel task
  release.resolve ()
  expect (← Async.block (awaitFinished task 500)) "cancelled opening did not settle"
  AsyncTask.block task

def cancelledOpeningTests : IO Unit := do
  let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
  let called ← IO.mkRef false
  let application : Server.Application := fun _ => called.set true
  let reported ← IO.mkRef (#[] : Array Server.Error)
  let config : Server.Config := { onError := fun error => reported.modify (·.push error) }
  let result ← cancelPendingOpening fun policy =>
    Server.handleHttp1 transport.stream policy application config
  expect ((← transport.writes.get).isEmpty && !(← called.get))
    "cancelled HTTP/1 opening sent a response or invoked the application"
  let .error error := result | throw (IO.userError "cancelled HTTP/1 opening succeeded")
  expect (error.kind == .runtime && error.message.contains "cancelled" && (← reported.get) == #[error])
    "cancelled HTTP/1 opening did not report cancellation exactly once"
  expect ((← transport.aborts.get) == 1 && (← transport.retirements.get) == 1)
    "cancelled HTTP/1 opening did not abort and retire its stream exactly once"

  reported.set #[]
  let decision ← cancelPendingOpening fun policy => do
    let handler ← takeHandler <| Server.extendedConnectHandler policy application config
    handler (h2Request (Http2.Headers.singleton "sec-websocket-version" "13"))
  expect (decision matches .reject _) "cancelled HTTP/2 opening was accepted"
  let #[error] ← reported.get | throw (IO.userError "cancelled HTTP/2 opening did not report exactly once")
  expect (error.kind == .runtime && error.message.contains "cancelled")
    "cancelled HTTP/2 opening did not report cancellation"

def shortRetirementDeadlineTest : IO Unit := do
  let config : Server.Config := { retirementTimeoutMs := 1 }
  for cancel in [false, true] do
    let label := if cancel then "cancelled opening" else "rejection"
    for i in [:160] do
      let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
      let start := fun policy => Server.handleHttp1 transport.stream policy (fun _ => pure ()) config
      if cancel then
        let result ← cancelPendingOpening start
        expect (result matches .error { kind := .runtime, .. }) "HTTP/1 opening was not cancelled"
      else
        let result ← Async.block <| start (fun _ => pure (.reject {}))
        expect (result.isOk || (result matches .error { kind := .timeout, .. }))
          "unexpected HTTP/1 rejection failure"
        expect ((← rejectionText transport).startsWith "HTTP/1.1 403 ") "missing HTTP/1 rejection"
      -- A late retirement can start after the handler stops waiting.
      if (← transport.retirements.get) == 0 then IO.sleep 150
      expect ((← transport.retirements.get) == 1)
        s!"HTTP/1 {label} {i} did not retire exactly once with a 1 ms deadline"

def invalidPolicyRejectionTest : IO Unit := do
  let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
  let result ← Async.block <| Server.handleHttp1 transport.stream
    (fun _ => pure (.reject { status := 200 })) (fun _ => pure ()) {
      openingTimeoutMs := 200, openingWriteTimeoutMs := 100, retirementTimeoutMs := 20
    }
  match result with
  | .error error =>
      expect (error.kind == .invalidArgument) "invalid policy rejection returned the wrong error"
  | .ok _ => throw (IO.userError "invalid policy rejection succeeded")
  let text ← rejectionText transport
  expect (text.startsWith "HTTP/1.1 500 ")
    "invalid policy rejection did not fall back to status 500"

def upgradeRequiredTest : IO Unit := do
  let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
  let result ← Async.block <| Server.handleHttp1 transport.stream
    (fun _ => pure (.reject { status := 426 })) (fun _ => pure ())
  expect result.isOk "426 rejection failed"
  let lines := (← rejectionText transport).splitOn "\r\n"
  expect (lines.contains "HTTP/1.1 426 Upgrade Required" &&
    lines.contains "connection: close, Upgrade" && lines.contains "upgrade: websocket")
    "426 omitted Upgrade or its Connection option"

def acceptedShutdownFailureTest : IO Unit := do
  let .ok close := Frame.encode .client (some 0x22334455) { opcode := .close }
    | throw (IO.userError "could not encode Close")
  for waitForShutdown in [false, true] do
    let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n" ++ close))
    let reported ← IO.mkRef (#[] : Array Server.ErrorKind)
    let stream := { transport.stream with
      finishSendImpl := fun _ => pure (.error (Transport.Failure.closed "finish failed")) }
    let result ← Async.block <| Server.handleHttp1 stream
      (fun _ => pure (.accept {})) (fun session => do
        if waitForShutdown then discard <| Connection.wait session.connection)
      { onError := fun error => reported.modify (·.push error.kind) }
    let .error error := result | throw (IO.userError "failed WebSocket shutdown succeeded")
    expect (error.kind == .transport && error.message.contains "finish failed")
      "WebSocket shutdown lost the transport failure"
    expect ((← reported.get) == #[.transport])
      "WebSocket shutdown did not report the transport failure exactly once"

def abortDuringRetirementTest : IO Unit := do
  let .ok close := Frame.encode .client (some 0x22334455) { opcode := .close }
    | throw (IO.userError "could not encode Close")
  let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n" ++ close))
  let retiring : IO.Promise Unit ← IO.Promise.new
  let release : IO.Promise Unit ← IO.Promise.new
  let stream := { transport.stream with retireImpl := fun _ => do
    retiring.resolve ()
    discard <| Async.ofTask release.result? }
  let stopped ← IO.mkRef (none : Option Connection.Termination)
  let reported ← IO.mkRef (#[] : Array Server.Error)
  let result ← Async.block <| Server.handleHttp1 stream (fun _ => pure (.accept {}))
    (fun session => do
      expect (← awaitFinished retiring.result? 500) "server did not start graceful retirement"
      Connection.requestAbort session.connection
      release.resolve ()
      stopped.set (some (← Connection.wait session.connection)))
    { onError := fun error => reported.modify (·.push error) }
  let some termination ← stopped.get | throw (IO.userError "application did not observe shutdown")
  expect (termination.localClose?.isSome && termination.peerClose?.isSome)
    "retirement started before completing the Close handshake"
  expect (termination.kind == .aborted) "graceful retirement lost an explicit abort"
  let .error error := result | throw (IO.userError "aborted retirement returned success")
  expect (error.kind == .runtime && (← reported.get) == #[error])
    "aborted retirement did not propagate exactly once to onError"

def rejectionRetirementTests : IO Unit := do
  for stall in [true, false] do
    let transport ← memoryStream (some (requestWire "Sec-WebSocket-Version: 13\r\n"))
    let release : IO.Promise Unit ← IO.Promise.new
    let reported ← IO.mkRef (#[] : Array Server.ErrorKind)
    let stream := { transport.stream with
      abortImpl := do
        transport.stream.abort
        release.resolve ()
      retireImpl := fun _ => do
        transport.stream.retire
        if stall then
          discard <| Async.ofTask release.result?
        else
          throw (IO.userError "retirement failed") }
    let task ← Async.toIO <| Server.handleHttp1 stream
      (fun _ => pure (.reject {})) (fun _ => pure ()) {
        retirementTimeoutMs := 25
        onError := fun error => reported.modify (·.push error.kind)
      }
    let completed ← Async.block (awaitFinished task 500)
    release.resolve ()
    expect completed "HTTP/1 rejection retirement exceeded its deadline"
    let expected := if stall then Server.ErrorKind.timeout else .transport
    let .error error ← Async.block (Async.ofAsyncTask task)
      | throw (IO.userError "HTTP/1 rejection succeeded despite retirement failure")
    expect (error.kind == expected) "HTTP/1 rejection returned the wrong retirement error"
    expect ((← reported.get) == #[expected])
      "HTTP/1 rejection did not report the retirement error exactly once"
    expect ((← rejectionText transport).startsWith "HTTP/1.1 403 ")
      "retirement failure changed the HTTP/1 rejection"
    expect ((← transport.aborts.get) == 1 && (← transport.retirements.get) == 1)
      "failed rejection retirement did not abort exactly once"

def parsedHeadTests : IO Unit := do
  let .ok (.done head remaining) := (Handshake.Http1.Parser.request {}).feed
      ((requestWire "Sec-WebSocket-Version: 13\r\n") ++ "coalesced".toUTF8)
    | throw (IO.userError "failed to parse the opening fixture")
  expect (remaining == "coalesced".toUTF8) "parser did not retain subsequent bytes"
  let transport ← memoryStream none
  let reads ← IO.mkRef 0
  let stream := { transport.stream with recvImpl := fun _ => do
    reads.modify (· + 1)
    pure (.error (Transport.Failure.protocol "opening head was read twice")) }
  let seen ← IO.mkRef false
  let result ← Async.block <| Server.handleHttp1Request stream head (fun request => do
    expect (request.target == "/chat" && request.authority == "example.test") "parsed request metadata changed"
    seen.set true
    pure (.reject { status := 403 })) (fun _ => throw (IO.userError "rejected opening reached application"))
  expect result.isOk "parsed opening rejection did not complete"
  expect ((← seen.get) && (← reads.get) == 0) "parsed opening read the transport before policy rejection"
  expect ((← rejectionText transport).startsWith "HTTP/1.1 403 ") "parsed opening emitted wrong status"
  expect ((← transport.aborts.get) == 0 && (← transport.retirements.get) == 1)
    "successful rejection aborted the writer before retirement"
  let failed ← memoryStream none
  let failedStream := { failed.stream with
    finishSendImpl := fun _ => pure (.error (Transport.Failure.closed "finish failed")) }
  let result ← Async.block <| Server.handleHttp1Request failedStream head
    (fun _ => pure (.reject {})) (fun _ => pure ())
  expect (result matches .error { kind := .transport, .. })
    "failed rejection shutdown did not report a transport error"
  expect ((← failed.aborts.get) == 1 && (← failed.retirements.get) == 1)
    "failed rejection shutdown did not abort and retire the transport"
  let limited ← memoryStream none
  let reached ← IO.mkRef false
  let rejected ← Async.block <| Server.handleHttp1Request limited.stream head
    (fun _ => do reached.set true; pure (.reject {})) (fun _ => pure ())
    { connection := { limits := { maxHeaderCount := 1 } } }
  expect (!rejected.isOk && !(← reached.get)) "parsed opening ignored configured metadata limits"
  expect ((← rejectionText limited).startsWith "HTTP/1.1 400 ") "oversized parsed head did not receive a final rejection"

  let .ok text := Frame.encode .client (some 0x11223344) {
      opcode := .text, payload := "first frame".toUTF8 }
    | throw (IO.userError "could not encode coalesced text")
  let .ok close := Frame.encode .client (some 0x22334455) { opcode := .close }
    | throw (IO.userError "could not encode coalesced Close")
  let .ok (.done parsed tail) := (Handshake.Http1.Parser.request {}).feed
      (requestWire "Sec-WebSocket-Version: 13\r\n" ++ text ++ close)
    | throw (IO.userError "could not parse request with coalesced frames")
  let accepted ← memoryStream none
  let upgraded ← Transport.Http1.withInitialInbound accepted.stream tail
  let result ← Async.block <| Server.handleHttp1Request upgraded parsed
    (fun _ => pure (.accept {})) (fun session => do
      let .ok (some (.message message)) ← Connection.receive session.connection
        | throw (IO.userError "application did not receive the coalesced message")
      expect (message.data == "first frame".toUTF8) "upgrade changed the first frame")
  expect result.isOk "parsed opening with coalesced frames failed"
  let writes ← accepted.writes.get
  expect ((writes[0]? >>= Header.asciiString?).any (·.startsWith "HTTP/1.1 101 "))
    "parsed opening did not write the upgrade before responding to frames"

def exactWireLimitTest : IO Unit := do
  let wire := requestWire "Sec-WebSocket-Version:13\r\n"
  let transport ← memoryStream (some wire)
  let result ← Async.block <| Server.handleHttp1 transport.stream
    (fun _ => pure (.reject { status := 403 })) (fun _ => pure ())
    { connection := { limits := { maxHandshakeBytes := wire.size } } }
  expect (result.isOk && (← rejectionText transport).startsWith "HTTP/1.1 403 ")
    "raw opening at its exact wire-byte limit did not reach policy"

def main : IO Unit := do
  http1VersionTests
  http2VersionTests
  http2RejectionOctetsTest
  http2RejectionHeaderTests
  openingDeadlineTests
  cancelledOpeningTests
  shortRetirementDeadlineTest
  stalledPolicyLifetimeTest
  invalidPolicyRejectionTest
  upgradeRequiredTest
  acceptedShutdownFailureTest
  abortDuringRetirementTest
  rejectionRetirementTests
  parsedHeadTests
  exactWireLimitTest
  IO.println "server opening tests passed"
