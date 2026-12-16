module

import all Ws.Connection

open Std.Async
open Ws

def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def takeStart (label : String) : Except Connection.SendError Connection.Connection →
    IO Connection.Connection
  | .ok connection => pure connection
  | .error error => throw (IO.userError s!"{label}: {error.message}")

def takeSend (label : String) : Except Connection.SendError Unit → IO Unit
  | .ok _ => pure ()
  | .error error => throw (IO.userError s!"{label}: {error.message}")

def takeReceive (label : String) :
    Except Connection.ReceiveError (Option Message.Event) → IO (Option Message.Event)
  | .ok event => pure event
  | .error error => throw (IO.userError s!"{label}: {error.message}")

def closeChannel (channel : Std.CloseableChannel α) : BaseIO Unit := do
  discard <| channel.close.toBaseIO

partial def awaitTaskFinished (task : Task α) (remainingMs : Nat) : Async Bool := do
  if ← IO.hasFinished task then
    pure true
  else if remainingMs == 0 then
    pure false
  else
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)
    awaitTaskFinished task (remainingMs - 1)

partial def awaitWriteCount (capture : IO.Ref (Array ByteArray)) (count remainingMs : Nat) :
    Async Bool := do
  if (← capture.get).size >= count then
    pure true
  else if remainingMs == 0 then
    pure false
  else
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)
    awaitWriteCount capture count (remainingMs - 1)

structure Link where
  client : Transport.ByteStream
  server : Transport.ByteStream
  clientWire : IO.Ref (Array ByteArray)
  serverWire : IO.Ref (Array ByteArray)

def stream (incoming outgoing : Std.CloseableChannel ByteArray)
    (capture : IO.Ref (Array ByteArray)) : Transport.ByteStream := {
  version := .http1
  recvImpl := fun _ => do
    pure (.ok (← await (← incoming.recv)))
  sendImpl := fun bytes => do
    capture.modify (·.push bytes)
    match ← await (← outgoing.send bytes) with
    | .ok _ => pure (.ok ())
    | .error _ => pure (.error (Transport.Failure.closed "test link is closed"))
  finishSendImpl := fun _ => do
    closeChannel outgoing
    pure (.ok ())
  abortImpl := do
    closeChannel incoming
    closeChannel outgoing
  retireImpl := fun _ => pure ()
}

def link : IO Link := do
  let clientToServer ← Std.CloseableChannel.new (some 1)
  let serverToClient ← Std.CloseableChannel.new (some 1)
  let clientWire ← IO.mkRef #[]
  let serverWire ← IO.mkRef #[]
  pure {
    client := stream serverToClient clientToServer clientWire
    server := stream clientToServer serverToClient serverWire
    clientWire, serverWire
  }

def maskKey (frame : ByteArray) : Option ByteArray := do
  if frame.size < 6 || (frame[1]! &&& 0x80) == 0 then none else pure ()
  let lengthCode := (frame[1]! &&& 0x7f).toNat
  let offset := if lengthCode < 126 then 2 else if lengthCode == 126 then 4 else 10
  if offset + 4 <= frame.size then some (frame.extract offset (offset + 4)) else none

def cleanPairTest : IO Unit := Async.block do
  let transport ← link
  let client ← takeStart "client start" (← Connection.start .client transport.client)
  let server ← takeStart "server start" (← Connection.start .server transport.server)

  for label in #["first text", "second text"] do
    takeSend label (← Connection.sendText client "same payload")
    match ← takeReceive "server text" (← Connection.receive server) with
    | some (.message message) =>
        expect (message.kind == .text && message.data == "same payload".toUTF8 &&
          !message.compressed)
          "received text differs"
    | _ => throw (IO.userError "server did not receive a text message")
  let clientWire ← transport.clientWire.get
  expect (clientWire.size >= 2) "client wire did not capture two frames"
  let firstKey := maskKey clientWire[0]!
  let secondKey := maskKey clientWire[1]!
  expect (firstKey.isSome && secondKey.isSome)
    "client frames were not masked in the required direction"

  takeSend "ping" (← Connection.ping client "probe".toUTF8)
  match ← takeReceive "server ping" (← Connection.receive server) with
  | some (.ping payload) => expect (payload == "probe".toUTF8) "Ping payload differs"
  | _ => throw (IO.userError "server did not deliver Ping")
  match ← takeReceive "client pong" (← Connection.receive client) with
  | some (.pong payload) => expect (payload == "probe".toUTF8) "Pong payload differs"
  | _ => throw (IO.userError "client did not receive automatic Pong")

  takeSend "unsolicited pong" (← Connection.pong client "notice".toUTF8)
  match ← takeReceive "server unsolicited pong" (← Connection.receive server) with
  | some (.pong payload) => expect (payload == "notice".toUTF8) "unsolicited Pong differs"
  | _ => throw (IO.userError "server did not receive unsolicited Pong")

  let closeResult ← Connection.close client
  let clientTermination ← match closeResult with
    | .ok termination => pure termination
    | .error error => throw (IO.userError s!"client close: {error.message}")
  let serverTermination ← Connection.wait server
  expect (clientTermination.kind == .clean && serverTermination.kind == .clean)
    "close handshake was not clean"
  expect (← client.runtime.writeGate.atomically get) "clean retirement left the write gate open"
  match ← Connection.sendText client "late" with
  | .error error => expect (error.kind == .closed) "send-after-close returned wrong error"
  | .ok _ => throw (IO.userError "send-after-close succeeded")

def timeoutTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 0)
  let outbound ← Std.CloseableChannel.new (some 8)
  let capture ← IO.mkRef #[]
  let connection ← takeStart "timeout start" (← Connection.start .client
    (stream inbound outbound capture) { closeTimeoutMs := 20, retireTimeoutMs := 20 })
  let result ← Connection.close connection
  let termination ← match result with
    | .ok termination => pure termination
    | .error error => throw (IO.userError s!"timeout close send: {error.message}")
  expect (termination.kind == .timeout) "silent peer did not trigger close timeout"

def shutdownFailureTest : IO Unit := Async.block do
  for failFinish in [true, false] do
    let transport ← link
    let retireCount ← IO.mkRef 0
    let stream := { transport.client with
      finishSendImpl := fun _ =>
        if failFinish then pure (.error (Transport.Failure.closed "finish failed"))
        else pure (.ok ())
      retireImpl := fun _ => do
        retireCount.modify (· + 1)
        unless failFinish do
          Std.Async.sleep 1
          throw (IO.userError "drain failed") }
    let client ← takeStart "shutdown failure" (← Connection.start .client stream)
    let closeWire := (Frame.encode .server none { opcode := .close }).toOption.get!
    expect (← transport.server.send closeWire).isOk "failed to send peer Close"
    let termination ← Connection.wait client
    let reason := if failFinish then "finish failed" else "drain failed"
    expect (termination.kind == .transportError && termination.detail?.any (·.contains reason))
      s!"lost transport failure after WebSocket Close: {reason}"
    expect ((← retireCount.get) == 1) "shutdown failure did not retire exactly once"
    expect ((← Connection.receive client) matches .ok (some (.close _)))
      "shutdown failure hid the buffered Close"
    expect ((← Connection.receive client) matches .error { kind := .transport, .. })
      "shutdown failure was reported as EOF"

-- A separately composed Async helper must not silently move its post-wait
-- continuation onto the ordinary worker pool.
#check_failure (inferInstance : MonadLiftT Async Transport.FinishIO)

private def blockingFinishSend (yieldFirst : Bool)
    (waiting resume started release : IO.Promise Unit) :
    Transport.FinishIO (Except Transport.Failure Unit) := do
  if yieldFirst then
    waiting.resolve ()
    discard <| Transport.FinishIO.awaitPromise? resume
  started.resolve ()
  -- Keep blocking until both Close and an independent worker task finish.
  while !(← release.isResolved) do IO.sleep 1
  pure (.ok ())

def blockingFinishSendTest (yieldFirst : Bool) : IO Unit := do
  let transport ← link
  let waiting ← IO.Promise.new
  let resume ← IO.Promise.new
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let retired ← IO.Promise.new
  let stream := { transport.client with
    finishSendImpl := fun _ => blockingFinishSend yieldFirst waiting resume started release
    retireImpl := fun _ => retired.resolve () }
  let client ← takeStart "blocking finishSend"
    (← Connection.start .client stream { closeTimeoutMs := 50 })
  let wire := (Frame.encode .server none { opcode := .close }).toOption.get!
  let start ← IO.monoMsNow
  try
    let closing ← Async.toIO (Connection.close client)
    expect ((← Async.block transport.server.recv?) matches .ok (some _))
      "application Close was not written"
    expect (← Async.block (transport.server.send wire)).isOk "failed to send peer Close"
    -- Use the test thread for the watchdog so even a blocked worker can fail
    -- the test without preventing release of the transport callback.
    if yieldFirst then
      while !(← waiting.isResolved) && (← IO.monoMsNow) - start < 1000 do IO.sleep 1
      expect ((← waiting.isResolved) && !(← started.isResolved)) "finishSend skipped its wait"
      resume.resolve ()
    while !(← started.isResolved) && (← IO.monoMsNow) - start < 1000 do IO.sleep 1
    expect (← started.isResolved) "Close did not reach finishSend"
    let worker ← IO.asTask (pure ())
    if yieldFirst then
      -- Once the independent task has run, deliberately occupy the sole
      -- worker. Forwarding the owner's timeout must still finish Close.
      let busy ← IO.Promise.new
      BaseIO.chainTask worker fun _ => do
        busy.resolve ()
        while !(← release.isResolved) do IO.sleep 1
      while !(← busy.isResolved) && (← IO.monoMsNow) - start < 1000 do IO.sleep 1
      expect ((← busy.isResolved) && !(← IO.hasFinished closing))
        "expected a busy ordinary worker before the Close deadline"
    while (!(← IO.hasFinished closing) || !(← IO.hasFinished worker)) &&
        (← IO.monoMsNow) - start < 1000 do IO.sleep 1
    expect (← IO.hasFinished closing) "blocking finishSend defeated the public Close deadline"
    expect (← IO.hasFinished worker) "blocking finishSend starved the ordinary worker"
    let .ok result ← AsyncTask.block closing
      | throw (IO.userError "application Close did not return a termination")
    expect (result.kind == .timeout && (← retired.isResolved) && (← IO.monoMsNow) - start ≥ 45)
      "Close must time out and retire while finishSend is still blocked"
  finally
    resume.resolve ()
    release.resolve ()

def cancelledCloseAdmissionTest : IO Unit := do
  let transport ← link
  let client ← takeStart "Close cancellation" (← Connection.start .client transport.client)
  let token ← Std.CancellationToken.new
  let contended ← IO.Promise.new
  let state := client.runtime.state
  let .ok value := Message.Close.create .client (some .normalClosure)
    | throw (IO.userError "invalid Close fixture")
  let claim := Connection.claimClose client.runtime value (some token) .application
  let closing ← state.atomically (m := IO) do
    let task ← IO.asTask (prio := .dedicated) do
      -- Attempt the actual transition with a live token. The same claim
      -- must check it again when the lock becomes available.
      let live := !(← token.isCancelled)
      let blocked := (← state.tryAtomically claim).isNone
      contended.resolve (live && blocked)
      state.atomically claim
    expect (← IO.wait contended.result!) "Close did not contend for the phase lock"
    token.cancel
    return task
  expect ((← AsyncTask.block closing) matches .cancelled)
    "Close committed despite cancellation during admission"
  expect ((← Async.block (Connection.closeWithCancellation client token)) matches
      .error { kind := .cancelled, .. }) "cancelled Close reported success"
  expect (!(← client.runtime.closeStarted.isResolved) && (← transport.clientWire.get).isEmpty)
    "cancelled Close started the deadline or wrote a frame"
  takeSend "send after cancelled Close" (← Async.block (Connection.sendText client "still open"))
  Connection.requestAbort client
  discard <| Async.block (Connection.wait client)

def blockingRetirementTimeoutTest (yieldFirst : Bool) : IO Unit := do
  for receivedClose in [true, false] do
    let transport ← link
    let abortedAt ← IO.mkRef 0
    let blocking ← IO.mkRef false
    let retired ← IO.Promise.new
    let stream := { transport.client with
      abortImpl := do
        abortedAt.set (← IO.monoMsNow)
        transport.client.abort
      retireImpl := fun _ => do
        if yieldFirst then Std.Async.sleep 1
        blocking.set true
        IO.sleep 200
        retired.resolve () }
    let client ← takeStart "blocking retirement"
      (← Connection.start .client stream { retireTimeoutMs := 10 })
    -- Observe the public wait task from the test thread. After the yield the
    -- callback can occupy the only worker, delaying any Async test continuation.
    let waiting ← Async.toIO (Connection.wait client)
    let start ← IO.monoMsNow
    if receivedClose then
      let wire := (Frame.encode .server none { opcode := .close }).toOption.get!
      expect (← Async.block (transport.server.send wire)).isOk "failed to send peer Close"
    else
      expect (← Async.block transport.server.finishSend).isOk "failed to send EOF"
    let termination ← AsyncTask.block waiting
    let elapsed := (← IO.monoMsNow) - start
    let abortMs := (← abortedAt.get) - start
    let expected := if receivedClose then Connection.TerminationKind.timeout else .endOfStream
    expect (termination.kind == expected && (← client.runtime.terminal.isResolved))
      "blocking retirement did not publish the expected termination"
    let mode := if yieldFirst then "resumed" else "synchronous"
    let trigger := if receivedClose then "Close" else "EOF"
    let stats := s!"10ms {mode} retirement after {trigger}, abort {abortMs}ms, wait {elapsed}ms"
    expect (abortMs >= 8 && abortMs ≤ elapsed && elapsed < 50 &&
      (← blocking.get) && !(← retired.isResolved)) stats
    if yieldFirst then IO.println stats
    discard <| IO.wait retired.result?

def finalEventBeforeEofTest : IO Unit := Async.block do
  let transport ← link
  let client ← takeStart "final event" (← Connection.start .client transport.client)
  let incoming := client.runtime.incoming
  -- Pause between the two probes in receive. The reader enqueues its last
  -- event and the owner closes the channel before the second probe runs.
  expect (← incoming.tryRecv).isNone "expected an initially empty event queue"
  let closeWire := (Frame.encode .server none { opcode := .close }).toOption.get!
  expect (← transport.server.send closeWire).isOk "failed to send final Close"
  expect ((← Connection.wait client).kind == .clean) "final Close did not finish cleanly"
  expect ((← Connection.afterEmptyProbe incoming) matches some (some (.close _)))
    "EOF hid the final Close enqueued after an empty probe"
  expect ((← Connection.receive client) matches .ok none)
    "the final Close must be delivered exactly once before EOF"

def stalledEofRetirementTest : IO Unit := Async.block do
  let aborted ← IO.Promise.new
  let calls ← IO.mkRef (#[] : Array String)
  let transport : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => pure (.ok none)
    sendImpl := fun _ => pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := do
      calls.modify (·.push "abort")
      aborted.resolve ()
    retireImpl := fun _ => do
      calls.modify (·.push "retire")
      discard <| Async.ofTask aborted.result?
  }
  let connection ← takeStart "EOF retirement" (← Connection.start .client transport {
    retireTimeoutMs := 20
  })
  let waiting ← Async.toIO (Connection.wait connection)
  unless ← awaitTaskFinished waiting 500 do
    Connection.requestAbort connection
    throw (IO.userError "stalled HTTP/1 EOF retirement blocked the connection owner")
  expect ((← Async.ofAsyncTask waiting).kind == .endOfStream)
    "stalled retirement changed the missing WebSocket Close result"
  expect ((← calls.get) == #["retire", "abort"])
    "HTTP/1 EOF must try retirement first and abort if it stalls"

def compressionTest : IO Unit := Async.block do
  let transport ← link
  let parameters : PerMessageDeflate.Parameters := {}
  let config : Connection.Config := { compressionThreshold := 0 }
  let client ← takeStart "compressed client"
    (← Connection.start .client transport.client config (some parameters))
  let server ← takeStart "compressed server"
    (← Connection.start .server transport.server config (some parameters))
  let payload := String.join (List.replicate 1024 "compressible payload ")
  for text in #[payload, "", payload] do
    takeSend "compressed send" (← Connection.sendText client text)
    match ← takeReceive "compressed receive" (← Connection.receive server) with
    | some (.message message) =>
        expect (message.kind == .text && message.data == text.toUTF8 && !message.compressed)
          "compressed message did not roundtrip"
    | _ => throw (IO.userError "compressed message was not delivered")
  let wire ← transport.clientWire.get
  expect (wire.size == 3 && wire.all fun frame => (frame[0]! &&& 0x40) != 0)
    "expected three compressed messages with RSV1 set"
  expect ((wire[1]![1]! &&& 0x7f) == 1)
    "the compressed empty message must carry one byte"
  discard <| Connection.close client
  discard <| Connection.wait server

def invalidOutboundTest : IO Unit := Async.block do
  let transport ← link
  let client ← takeStart "invalid outbound client"
    (← Connection.start .client transport.client)
  match ← Connection.send client { kind := .text, data := ByteArray.mk #[0xff] } with
  | .error error => expect (error.kind == .invalidArgument) "invalid UTF-8 returned wrong error"
  | .ok _ => throw (IO.userError "invalid outbound UTF-8 was accepted")
  Connection.requestAbort client
  discard <| Connection.wait client

def closeStopsSameChunkTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 2)
  let outbound ← Std.CloseableChannel.new (some 8)
  let capture ← IO.mkRef #[]
  let closeWire ← match Frame.encode .server none {
      opcode := .close, payload := ByteArray.mk #[0x03, 0xe8] } with
    | .ok bytes => pure bytes
    | .error error => throw (IO.userError s!"encode peer Close: {error.message}")
  let lateData ← match Frame.encode .server none {
      opcode := .text, payload := "late".toUTF8 } with
    | .ok bytes => pure bytes
    | .error error => throw (IO.userError s!"encode late data: {error.message}")
  match ← await (← inbound.send (closeWire.append lateData)) with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "could not stage coalesced Close input")
  let client ← takeStart "terminal chunk client"
    (← Connection.start .client (stream inbound outbound capture))
  let termination ← Connection.wait client
  expect (termination.kind == .clean)
    "data following Close in one chunk preempted the clean handshake"
  let writes ← capture.get
  expect (writes.size == 1) "peer Close did not produce exactly one reply"
  let (_, frames) ← match (Frame.Decoder.new .server).feed writes[0]! with
    | .ok decoded => pure decoded
    | .error error => throw (IO.userError s!"decode Close reply: {error.message}")
  expect (frames.size == 1 && frames[0]!.opcode == .close &&
      frames[0]!.payload == ByteArray.mk #[0x03, 0xe8])
    "Close reply did not echo the peer status exactly"

def expectFailureClose (capture : IO.Ref (Array ByteArray)) (code : Nat)
    (label : String) : IO Unit := do
  let writes ← capture.get
  expect (!writes.isEmpty) s!"{label}: no Close frame was written"
  let mut decoder := Frame.Decoder.new .server
  let mut frames : Array Frame.Frame := #[]
  for wire in writes do
    let (next, decoded) ← match decoder.feed wire with
      | .ok result => pure result
      | .error error => throw (IO.userError s!"{label}: decode Close: {error.message}")
    decoder := next
    frames := frames.append decoded
  let expected := ByteArray.mk #[UInt8.ofNat (code / 256), UInt8.ofNat code]
  expect (frames.size == 1 && frames[0]!.opcode == .close &&
      frames[0]!.payload == expected)
    s!"{label}: wrong failure Close"

def truncatedCompressionTest : IO Unit := Async.block do
  -- The second frame contains all of "Hello" but lacks its sync block header.
  for wire in #[ByteArray.mk #[0xc1, 0],
      ByteArray.mk #[0xc1, 6, 0xf2, 0x48, 0xcd, 0xc9, 0xc9, 0x07]] do
    let transport ← link
    expect (← transport.server.send wire).isOk "failed to stage compressed input"
    let client ← takeStart "truncated compression client"
      (← Connection.start .client transport.client {} (some {}))
    let .error error ← Connection.receive client
      | throw (IO.userError "published a truncated compressed message")
    expect (error.kind == .compression) "wrong truncated compression error"
    expect ((← Connection.wait client).kind == .protocolError)
      "truncated compression did not end the connection"
    expectFailureClose transport.clientWire 1002 "truncated compression"

def validPrefixBeforeProtocolFailureTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 2)
  let outbound ← Std.CloseableChannel.new (some 8)
  let capture ← IO.mkRef #[]
  let valid ← match Frame.encode .server none {
      opcode := .text, payload := "before failure".toUTF8 } with
    | .ok bytes => pure bytes
    | .error error => throw (IO.userError s!"encode valid prefix: {error.message}")
  let wire := valid.append (ByteArray.mk #[0x83, 0])
  match ← await (← inbound.send wire) with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "could not stage valid-prefix input")
  let client ← takeStart "valid-prefix client"
    (← Connection.start .client (stream inbound outbound capture))
  match ← takeReceive "valid-prefix receive" (← Connection.receive client) with
  | some (.message message) =>
      expect (message.kind == .text && message.data == "before failure".toUTF8)
        "the event preceding a malformed frame changed"
  | _ => throw (IO.userError "the event preceding a malformed frame was discarded")
  let termination ← Connection.wait client
  expect (termination.kind == .protocolError)
    "a malformed suffix did not terminate as a protocol failure"
  expectFailureClose capture 1002 "valid-prefix failure"

private def manualHandoff (gate : IO.Promise Bool) : IO Connection.ProtocolHandoff :=
  pure { stopped := AsyncTask.ofPurePromise gate, cancel := gate.resolve true }

def echoBeforeProtocolFailureTest : IO Unit := Async.block do
  -- Autobahn 3.4, 4.1.5 and 4.2.5 send a valid message, a bad header, then Ping.
  let text : Frame.Frame := { opcode := .text, payload := "Hello, world!".toUTF8 }
  let valid := (Frame.encode .client (some 0x12345678) text).toOption.get!
  let ping := (Frame.encode .client (some 0xabcdef01) { opcode := .ping }).toOption.get!
  let echo := (Frame.encode .server none text).toOption.get!
  for first in #[0xc1, 0x87, 0x8f] do
    let suffix := (valid.set! 0 first).append ping
    let wire := valid.append suffix
    for chunks in #[#[wire], #[valid, suffix], wire.data.map (fun b => ByteArray.mk #[b])] do
      let label := s!"header {first}, {chunks.size} reads"
      let inbound ← Std.CloseableChannel.new none
      for chunk in chunks do discard <| inbound.trySend chunk
      let capture ← IO.mkRef #[]
      let transport := stream inbound (← Std.CloseableChannel.new none) capture
      -- Let the reader reach the error before the application runs. Hold the
      -- handoff open until the echo completes, independent of scheduler speed.
      let gate ← IO.Promise.new
      let server ← takeStart label (← Connection.startWithHandoffTimer (manualHandoff gate)
        .server { transport with recvImpl := fun _ => do pure (.ok (← inbound.tryRecv)) })
      try
        let some (.message message) ← takeReceive label (← Connection.receive server)
          | throw (IO.userError s!"{label}: missing valid prefix")
        takeSend label (← Connection.send server message)
      finally
        gate.resolve false
      expect ((← Connection.wait server).kind == .protocolError) s!"{label}: expected failure"
      expect ((← capture.get) == #[echo, ByteArray.mk #[0x88, 2, 0x03, 0xea]])
        s!"{label}: expected just the echo then Close 1002"

def gatedProtocolHandoff (transport : Link) (timer : IO Connection.ProtocolHandoff) :
    IO (Connection.Connection × AsyncTask Bool) := do
  let wire := ByteArray.mk #[0x81, 1, 0x61, 0x80, 0]
  let stream := { transport.client with recvImpl := fun _ => pure (.ok (some wire)) }
  let client ← takeStart "protocol handoff"
    (← Connection.startWithHandoffTimer timer .client stream { retireTimeoutMs := 1 })
  let some (.message message) ← Connection.tryReceiveBufferedEvent client
    | throw (IO.userError "protocol handoff dropped the valid prefix")
  expect (message.kind == .text && message.data == "a".toUTF8)
    "protocol handoff did not publish the valid prefix"
  let some handoff ← client.runtime.state.atomically do pure (← get).protocolHandoff?
    | throw (IO.userError "missing protocol handoff")
  expect (!(← IO.hasFinished handoff.stopped)) "protocol handoff ended before the gate opened"
  return (client, handoff.stopped)

def abortDuringProtocolHandoffTest : IO Unit := do
  let (client, handoff) ← gatedProtocolHandoff (← link) (Connection.ProtocolHandoff.start 10000)
  -- Observe the real timer at publication, before a late tick can hide a leak.
  let stopped ← IO.Promise.new
  BaseIO.chainTask client.runtime.terminal.result? (sync := true) fun _ => do
    stopped.resolve (← IO.hasFinished handoff)
  Connection.requestAbort client
  let termination ← Async.block (Connection.wait client)
  expect (termination.kind == .aborted) "abort lost the race with the failure Close"
  expect (← IO.wait stopped.result!) "termination left the protocol handoff timer armed"
  expect (← AsyncTask.block handoff) "the handoff timer expired instead of being cancelled"

def closeDuringProtocolHandoffTest : IO Unit := do
  let transport ← link
  let gate ← IO.Promise.new
  let (client, handoff) ← gatedProtocolHandoff transport (manualHandoff gate)
  expect (← client.runtime.closeStarted.isResolved) "unbounded protocol handoff"
  let closing ← Async.toIO (Connection.close client)
  expect (!(← IO.hasFinished closing) && !(← client.runtime.closeWritten.isResolved))
    "application Close preempted the reader during handoff"
  gate.resolve false
  expect (!(← AsyncTask.block handoff)) "the handoff did not expire at the gate"
  let .ok result ← AsyncTask.block closing
    | throw (IO.userError "application Close failed to join the reserved Close")
  expect (result.kind == .protocolError && result.localClose?.bind (·.code?) == some .protocolError)
    "application Close replaced the protocol error status"
  expectFailureClose transport.clientWire 1002 "Close during protocol handoff"

def closeDuringAutomaticPongTest (stall : Bool) (throwOnAbort := false) : IO Unit := Async.block do
  let transport ← link
  let release ← IO.Promise.new
  let aborted ← IO.Promise.new
  let retired ← IO.Promise.new
  let stream := { transport.client with
    abortImpl := do
      aborted.resolve ()
      if throwOnAbort then throw (IO.userError "test abort failed")
      transport.client.abort
    retireImpl := fun _ => retired.resolve ()
    sendImpl := fun bytes => do
      transport.clientWire.modify (·.push bytes)
      if bytes[0]! == 0x8a then discard <| Async.ofTask release.result?
      pure (.ok ()) }
  let config : Connection.Config := if stall then { closeTimeoutMs := 100, retireTimeoutMs := 20 }
    else {}
  let client ← takeStart "held Pong" (← Connection.start .client stream config)
  let wire := ByteArray.mk #[0x81, 0x01, 0x61, 0x89, 0x00, 0x83, 0x00]
  let start ← IO.monoMsNow
  expect (← transport.server.send wire).isOk "failed to send text, Ping and reserved opcode"
  try
    expect (← awaitWriteCount transport.clientWire 1 500) "automatic Pong was not attempted"
    let .ok (some (.message message)) ← Connection.receive client
      | throw (IO.userError "missing text before the Ping")
    expect (message.kind == .text && message.data == "a".toUTF8) "wrong text before the Ping"
    let closing ← Async.toIO (Connection.close client)
    if stall then
      -- Keep Pong pending even through abort. Neither the caller nor the
      -- connection owner may depend on its completion to observe the timeout.
      expect (← Internal.waitTaskWithin closing 400) "Close hung behind automatic Pong"
      expect ((← Async.ofAsyncTask closing) matches .error { kind := .timeout, .. })
        "unwritten Close did not report a timeout"
      expect ((← client.runtime.closeWritten.isResolved) &&
          (client.runtime.closeWritten.result?.get matches some (.error { kind := .timeout, .. })))
        "Close write waiter did not receive the timeout"
      expect (← Internal.waitTaskWithin client.owner 400) "held Pong prevented retirement"
      expect ((← aborted.isResolved) && (← retired.isResolved) && (← IO.hasFinished client.deadline)
          && client.deadline.get.isOk && (← client.runtime.terminal.isResolved)
          && (← IO.monoMsNow) - start ≥ config.closeTimeoutMs)
        "held Pong did not complete the deadline, abort and retirement"
      let result ← Connection.wait client
      expect (result.kind == .timeout && result.localClose?.bind (·.code?) == some .protocolError)
        "timed-out reservation lost Close 1002"
      expect ((← transport.clientWire.get).size == 1) "Close overtook a stalled Pong"
      return
    release.resolve ()
    let .ok result ← Async.ofAsyncTask closing
      | throw (IO.userError "application Close failed to join the protocol Close")
    expect (result.kind == .protocolError && result.localClose?.bind (·.code?) == some .protocolError)
      "application Close replaced the known protocol error during Pong"
  finally
    release.resolve ()
  let writes ← transport.clientWire.get
  expect (writes.size == 2 && writes[0]![0]! == 0x8a) "expected Pong then one Close"
  let .ok (_, frames) := (Frame.Decoder.new .server).feed writes[1]!
    | throw (IO.userError "invalid Close after Pong")
  expect (frames.size == 1 && frames[0]!.opcode == .close &&
      frames[0]!.payload == ByteArray.mk #[0x03, 0xea]) "expected Close 1002 after Pong"

def preemptedWriteRetirementTest : IO Unit := do
  let transport ← link
  let writes ← IO.mkRef 0
  let retired ← IO.Promise.new
  let client ← takeStart "preempted write" (← Connection.start .client { transport.client with
    sendImpl := fun _ => do
      writes.modify (· + 1)
      pure (.ok ())
    retireImpl := fun _ => retired.resolve () })
  let wire := ByteArray.mk #[0x81, 0x80, 0, 0, 0, 0]
  let checked ← IO.Promise.new
  let resume ← IO.Promise.new
  let pause : BaseIO Unit := do
    checked.resolve ()
    discard <| IO.wait resume.result?
  let writing ← EAsync.asTask (prio := .dedicated) (Connection.sendWire client.runtime wire pause)
  try
    -- The writer has seen a live connection but has yet to acquire the gate.
    expect (← Async.block (awaitTaskFinished checked.result? 500)) "writer missed the gate"
    expect ((← client.runtime.state.tryAtomically get).isSome &&
        (← client.runtime.writeGate.tryAtomically get) == some false)
      "writer did not pause between the lifecycle check and the open write gate"
    Connection.requestAbort client
    expect (← Async.block (Internal.waitTaskWithin client.owner 500)) "preempted write blocked shutdown"
    expect ((← client.runtime.writeGate.atomically get) && (← retired.isResolved))
      "transport did not retire before the writer resumed"
  finally
    resume.resolve ()
  expect ((← AsyncTask.block writing) matches .error { kind := .closed, .. })
    "preempted writer passed the retired gate"
  expect ((← Async.block (Connection.sendWire client.runtime wire)) matches .error { kind := .closed, .. })
    "retired transport admitted a write"
  expect ((← writes.get) == 0) "sendImpl ran after retirement"

-- Keep the watchdog on the test thread even when a write occupies the only worker.
private def expectSettled (task : Task α) (message : String) : IO Unit := do
  let untilMs := (← IO.monoMsNow) + 1000
  while !(← IO.hasFinished task) && (← IO.monoMsNow) < untilMs do IO.sleep 1
  expect (← IO.hasFinished task) message

private def blockWrite (started release : IO.Promise Unit) : IO (Except Transport.Failure Unit) := do
  started.resolve ()
  while !(← release.isResolved) do IO.sleep 1
  pure (.ok ())

private def blockWorkerWrite (started release : IO.Promise Unit) :
    Async (Except Transport.Failure Unit) := do
  Async.ofAsyncTask (← IO.asTask (prio := .default) (blockWrite started release))

def retirementWakesWriteTest : IO Unit := do
  let transport ← link
  let started ← IO.Promise.new
  let retired ← IO.Promise.new
  let client ← takeStart "retirement wakeup" (← Connection.start .client { transport.client with
    sendImpl := fun _ => blockWorkerWrite started retired
    retireImpl := fun _ => retired.resolve () } { retireTimeoutMs := 2000 })
  let closing ← Async.toIO (Connection.close client)
  try
    expectSettled started.result? "Close did not reach the worker"
    expect (!(← retired.isResolved)) "transport retired before abort"
    Connection.requestAbort client
    -- The worker can only return once retirement runs. Require the owner to
    -- join it before the retirement budget can expire.
    expectSettled client.owner "retirement did not wake the pending write"
    expect ((← retired.isResolved) && (← IO.hasFinished client.writer) &&
        (← IO.hasFinished client.reader) && (← AsyncTask.block client.owner).kind == .aborted)
      "abort did not retire and join the blocked writer"
    expectSettled closing "abort left the Close caller pending"
    expect ((← AsyncTask.block closing) matches .error { kind := .cancelled, .. })
      "late write completion replaced the aborted Close"
  finally
    -- Unstick the worker on assertion failure.
    retired.resolve ()

def preloadedCloseDeadlineTest (synchronous : Bool) : IO Unit := do
  let transport ← link
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let aborted ← IO.Promise.new
  let retired ← IO.Promise.new
  let stream := { transport.client with
    recvImpl := fun _ => pure (.ok (some (ByteArray.mk #[0x88, 0])))
    sendImpl := fun bytes => do
      transport.clientWire.modify (·.push bytes)
      -- Also exercise a faulty adapter that blocks during initiation.
      if synchronous then blockWrite started release else blockWorkerWrite started release
    abortImpl := aborted.resolve ()
    retireImpl := fun _ => retired.resolve () }
  -- An inline writer would hang start itself. Keep release independent of
  -- both startup and the ordinary worker so that regression fails promptly.
  let startup ← IO.asTask (prio := .dedicated)
    (Connection.start .client stream { closeTimeoutMs := 100, retireTimeoutMs := 30 })
  let client ← try
    expectSettled startup "preloaded Close blocked Connection.start"
    let client ← takeStart "preloaded Close" (← AsyncTask.block startup)
    expectSettled started.result? "preloaded Close reply did not start"
    expect (!(← aborted.isResolved) && !(← IO.hasFinished client.owner))
      "preloaded Close timed out before startup completed"
    expectSettled client.owner "blocked initial Close reply prevented timeout publication"
    let result ← AsyncTask.block client.owner
    expect (result.kind == .timeout && result.peerClose?.isSome && result.localClose?.isSome &&
        (← IO.hasFinished client.deadline) && (← aborted.isResolved) &&
        (← client.runtime.terminal.isResolved) && !(← IO.hasFinished client.writer))
      "owner did not publish the peer Close timeout while the reply was blocked"
    unless synchronous do
      expect (← retired.isResolved) "blocked initial Close reply prevented retirement"
    pure client
  finally
    release.resolve ()
  expectSettled retired.result? "preloaded Close never retired the transport"
  expectSettled client.writer "preloaded Close left the writer running"
  expectSettled client.reader "preloaded Close left the reader running"
  let writes ← transport.clientWire.get
  expect (writes.size == 1 && writes[0]![0]! == 0x88 && writes[0]![1]! == 0x80)
    "expected exactly one masked empty Close reply"

def blockingEchoDeadlineTest : IO Unit := do
  let transport ← link
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let retired ← IO.Promise.new
  let wire := ByteArray.mk #[0x81, 1, 0x61, 0x83, 0]
  -- Keep the handoff armed through the deadline, even on a slow test host.
  let client ← takeStart "blocking echo" (← Connection.startWithHandoffTimer
    (Connection.ProtocolHandoff.start 10000)
    .client { transport.client with
      recvImpl := fun _ => pure (.ok (some wire))
      sendImpl := fun bytes =>
        if bytes[0]! == 0x81 then blockWorkerWrite started release else pure (.ok ())
      retireImpl := fun _ => retired.resolve () }
    { closeTimeoutMs := 100, retireTimeoutMs := 20 })
  let some (.message message) ← Connection.tryReceiveBufferedEvent client
    | throw (IO.userError "missing text before the reserved opcode")
  expect (message.kind == .text && message.data == "a".toUTF8) "wrong text for blocked echo"
  let waiting ← Async.toIO (Connection.wait client)
  let start ← IO.monoMsNow
  let echo ← Async.toIO (Connection.send client message)
  try
    while !(← started.isResolved) && (← IO.monoMsNow) - start < 500 do IO.sleep 1
    expect (← started.isResolved) "echo did not block during the protocol handoff"
    let state ← client.runtime.state.atomically get
    let some handoff := state.protocolHandoff?
      | throw (IO.userError "missing handoff during echo")
    let some (_, completion) := state.pendingWrites[0]?
      | throw (IO.userError "missing pending echo")
    -- Only the test thread and dedicated shutdown tasks can make progress.
    while !(← IO.hasFinished waiting) && (← IO.monoMsNow) - start < 500 do IO.sleep 1
    expect (← IO.hasFinished waiting) "blocked echo prevented Connection.wait"
    let result ← AsyncTask.block waiting
    expect (result.kind == .timeout && result.localClose?.bind (·.code?) == some .protocolError &&
        (← client.runtime.terminal.isResolved))
      "blocked echo prevented timeout publication with Close 1002"
    expect (← retired.isResolved) "blocked echo prevented transport retirement"
    expect ((← IO.hasFinished handoff.stopped) && (← AsyncTask.block handoff.stopped))
      "blocked echo prevented handoff timer cancellation"
    expect ((← completion.isResolved) &&
        (completion.result?.get matches some (.error { kind := .timeout, .. })))
      "termination did not settle the pending echo"
  finally
    release.resolve ()
  expectSettled client.writer "echo writer did not stop after release"
  expect ((← AsyncTask.block echo) matches .error { kind := .timeout, .. })
    "late echo completion replaced the timeout"

def blockingPongDeadlineTest (reserved : Bool) : IO Unit := do
  let inbound ← Std.CloseableChannel.new none
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let aborted ← IO.Promise.new
  let retired ← IO.Promise.new
  let writes ← IO.mkRef 0
  let transport := stream inbound (← Std.CloseableChannel.new none) (← IO.mkRef #[])
  let client ← takeStart "blocking Pong" (← Connection.start .client { transport with
    abortImpl := aborted.resolve ()
    retireImpl := fun _ => retired.resolve ()
    sendImpl := fun bytes => do
      writes.modify (· + 1)
      if bytes[0]! == 0x8a then blockWorkerWrite started release else pure (.ok ()) }
    { closeTimeoutMs := 100, retireTimeoutMs := 20 })
  -- Run the watchdog on the test thread. The sole worker stays inside Pong
  -- until both the joined Close and the connection owner have settled.
  let start ← IO.monoMsNow
  try
    let ping := ByteArray.mk #[0x81, 1, 0x61, 0x89, 0]
    -- A malformed suffix reserves Close 1002. Without it the application
    -- queues its own Close behind the very same blocked Pong.
    discard <| inbound.trySend (if reserved then ping ++ ByteArray.mk #[0x83, 0] else ping)
    while !(← started.isResolved) && (← IO.monoMsNow) - start < 500 do IO.sleep 1
    expect (← started.isResolved) "blocking Pong was not attempted"
    let closing ← Async.toIO (Connection.close client)
    expect (!(← IO.hasFinished closing)) "Close did not wait for the pending Pong"
    while !(← IO.hasFinished closing) && (← IO.monoMsNow) - start < 500 do IO.sleep 1
    expect (← IO.hasFinished closing) "public Close hung behind a blocking Pong"
    expect (((← AsyncTask.block closing) matches .error { kind := .timeout, .. }) &&
        (← IO.monoMsNow) - start ≥ 95)
      "blocking Pong did not time out the unwritten Close"
    while !(← IO.hasFinished client.owner) && (← IO.monoMsNow) - start < 500 do IO.sleep 1
    expect ((← IO.hasFinished client.owner) && (← aborted.isResolved) &&
        (← client.runtime.closeWritten.isResolved)) "blocking Pong prevented timeout publication"
    expect (← retired.isResolved) "blocked Pong prevented transport retirement"
    let result ← AsyncTask.block client.owner
    let expected := if reserved then CloseCode.protocolError else CloseCode.normalClosure
    expect (result.kind == .timeout && result.localClose?.bind (·.code?) == some expected)
      "blocking Pong lost the original Close status"
  finally
    release.resolve ()
  expectSettled client.writer "Pong writer did not stop after release"
  discard <| AsyncTask.block client.writer
  expect ((← writes.get) == 1) "writer sent another frame after Pong and retirement"

def separateReadFailureTest : IO Unit := Async.block do
  let transport ← link
  let client ← takeStart "separate reads" (← Connection.start .client transport.client)
  expect (← transport.server.send (ByteArray.mk #[0x81, 1, 0x61])).isOk "failed to send text"
  expect ((← Connection.receive client) matches .ok (some (.message _))) "missing text"
  expect (← transport.server.send (ByteArray.mk #[0x80, 0])).isOk "failed to send continuation"
  expect ((← Connection.wait client).kind == .protocolError) "missing continuation error"
  expect (← client.runtime.state.atomically do pure (← get).protocolHandoff?.isNone)
    "a previous read armed an unrelated protocol handoff"
  expectFailureClose transport.clientWire 1002 "failure on a later read"

def failureCloseDeadlineTest : IO Unit := do
  let inbound ← Std.CloseableChannel.new (some 1)
  let outbound ← Std.CloseableChannel.new (some 0)
  let capture ← IO.mkRef #[]
  -- Hold the failure Close write beyond the handoff, with the deadline still armed.
  discard <| inbound.trySend (ByteArray.mk #[0x81, 1, 0x61, 0x80, 0])
  let client ← takeStart "failure Close deadline" (← Connection.start .client
    (stream inbound outbound capture) { retireTimeoutMs := 1 })
  expect (← Async.block (awaitWriteCount capture 1 500)) "failure Close was not queued"
  let some handoff ← client.runtime.state.atomically do pure (← get).protocolHandoff?
    | throw (IO.userError "missing protocol handoff")
  expect (!(← AsyncTask.block handoff.stopped) && (← client.runtime.closeStarted.isResolved) &&
      !(← IO.hasFinished client.deadline)) "expected an armed Close deadline after handoff"
  -- Keep the sole worker busy while the dedicated owner joins the deadline.
  BaseIO.chainTask client.runtime.closeFinished.result? (prio := Task.Priority.max) fun _ =>
    IO.sleep 20
  let stopped ← IO.Promise.new
  BaseIO.chainTask client.runtime.terminal.result? (sync := true) fun _ => do
    stopped.resolve ((← IO.hasFinished handoff.stopped) && (← IO.hasFinished client.deadline))
  discard <| IO.wait (← outbound.recv)
  let termination ← Async.block (Connection.wait client)
  expect (termination.kind == .protocolError) "failure Close lost the protocol error"
  expect (← IO.wait stopped.result!) "termination left a connection timer armed"

def incrementalUtf8FailureTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 2)
  let outbound ← Std.CloseableChannel.new (some 8)
  let capture ← IO.mkRef #[]
  let invalid : Frame.Frame := {
    opcode := .text
    payload := ByteArray.mk #[0x61, 0xf0, 0x28, 0x8c, 0xbc, 0x62]
  }
  let wire ← match Frame.encode .server none invalid with
    | .ok bytes => pure bytes
    | .error error => throw (IO.userError s!"encode incremental UTF-8: {error.message}")
  -- The declared frame is deliberately incomplete, but the bytes already
  -- present prove that its text payload is invalid.
  match ← await (← inbound.send (wire.extract 0 5)) with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "could not stage incremental UTF-8 input")
  let client ← takeStart "incremental UTF-8 client"
    (← Connection.start .client (stream inbound outbound capture))
  let waiting ← Async.toIO (Connection.wait client)
  unless ← awaitTaskFinished waiting 500 do
    Connection.requestAbort client
    try discard <| Async.ofAsyncTask waiting catch _ => pure ()
    throw (IO.userError "invalid UTF-8 was not rejected before frame completion")
  let termination ← Async.ofAsyncTask waiting
  expect (termination.kind == .protocolError)
    "incremental invalid UTF-8 did not terminate as a protocol failure"
  expectFailureClose capture 1007 "incremental UTF-8 failure"

def incomingBackpressureTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 2)
  let outbound ← Std.CloseableChannel.new (some 8)
  let capture ← IO.mkRef #[]
  let first ← match Frame.encode .server none {
      opcode := .binary, payload := ByteArray.mk #[1] } with
    | .ok bytes => pure bytes
    | .error error => throw (IO.userError s!"encode first data: {error.message}")
  let second ← match Frame.encode .server none {
      opcode := .binary, payload := ByteArray.mk #[2] } with
    | .ok bytes => pure bytes
    | .error error => throw (IO.userError s!"encode second data: {error.message}")
  match ← await (← inbound.send (first.append second)) with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "could not stage backpressure input")
  let client ← takeStart "backpressure client" (← Connection.start .client
    (stream inbound outbound capture) { incomingCapacity := 1 })
  let termination ← Connection.wait client
  expect (termination.kind == .protocolError)
    "incoming capacity exhaustion did not terminate as a policy failure"
  let writes ← capture.get
  expect (writes.size == 1) "incoming capacity exhaustion did not write one Close"
  let (_, frames) ← match (Frame.Decoder.new .server).feed writes[0]! with
    | .ok decoded => pure decoded
    | .error error => throw (IO.userError s!"decode policy Close: {error.message}")
  expect (frames.size == 1 && frames[0]!.opcode == .close &&
      frames[0]!.payload == ByteArray.mk #[0x03, 0xf0])
    "incoming capacity exhaustion did not send Close 1008"

def osThreads : IO Nat := do
  let proc : System.FilePath := "/proc/self/task"
  if ← proc.pathExists then return (← proc.readDir).size
  return 0

def warmedThreadCount (parked : IO Bool) : IO Nat := do
  -- Lean adds a worker only when none are idle. Wait for each sleeper to
  -- start before queuing the next, with a shared deadline for smaller pools.
  let untilMs := (← IO.monoMsNow) + 50
  let warmup ← (Array.range 36).mapM fun _ => do
    let started ← IO.Promise.new
    let task ← IO.asTask do
      started.resolve ()
      IO.sleep (untilMs - (← IO.monoMsNow)).toUInt32
    discard <| IO.wait started.result?
    pure task
  for task in warmup do discard <| IO.wait task
  -- Keep the initial operations parked, including their shared watcher,
  -- while measuring the cost of 36 additional operations.
  for _ in [:500] do
    if ← parked then return ← osThreads
    IO.sleep 1
  throw (IO.userError "initial operations did not park")

def checkThreadGrowth (label : String) (baseline : Nat) : IO Unit := do
  if baseline == 0 then return
  let after ← osThreads
  IO.println s!"36 additional {label}, OS threads {baseline} → {after}"
  expect (after ≤ baseline + 2) s!"36 additional {label} grew OS threads from {baseline} to {after}"

def cancellationWatcherTest : IO Unit := Async.block do
  let start ← IO.monoMsNow
  for _ in [:32] do
    -- Capture the exact generation, so just clearing the registry cannot pass.
    let some watcher ← Connection.withCancellationWatch fun _ _ _ =>
        Connection.pendingCancellations.atomically do pure (← get).watcher?
      | throw (IO.userError "missing cancellation watcher")
    expect ((← watcher.stop.isCancelled) && (← IO.hasFinished watcher.done))
      "last deregistration returned before its watcher stopped"
    expect (← Connection.pendingCancellations.atomically do
      let state ← get
      pure (state.active.isEmpty && state.watcher?.isNone))
      "idle cancellation registry retained a watcher"
  -- Allow scheduling slack across the batch. Waiting a tick each time takes 1024 ms.
  expect ((← IO.monoMsNow) - start < 500) "watcher shutdown waited for the timer"

def idleReceiveTest : IO Unit := do
  let startBatch := fun (count : Nat) => (Array.range count).mapM fun _ => do
    let transport ← link
    let client ← takeStart "idle receive" (← Connection.start .client transport.client)
    let task ← Async.toIO (Connection.receive client)
    pure (client, transport.server, task)
  let initial ← startBatch 4
  let baseline ← warmedThreadCount <| initial.allM fun (client, _, _) =>
    client.runtime.state.atomically do pure ((← get).receiveWaiters.size == 1)
  let peers := (← startBatch 36) ++ initial
  IO.sleep 50
  -- Check the same parked promises across multiple cancellation scans. A
  -- polling receive would replace them, or keep execution on a running task.
  let signals ← peers.mapM fun (client, _, _) => do
    let waiters ← client.runtime.state.atomically do pure (← get).receiveWaiters
    let [(_, ready)] := waiters.toList | throw (IO.userError "receive did not park")
    pure ready.result?
  IO.sleep 80
  for signal in signals, (_, _, task) in peers do
    expect (!(← IO.hasFinished signal) && (← IO.getTaskState task) == .waiting)
      "idle receive woke without an event"
  checkThreadGrowth "idle connections with pending receives" baseline

  let message := (Frame.encode .server none { opcode := .text, payload := "ok".toUTF8 }).toOption.get!
  let close := (Frame.encode .server none { opcode := .close }).toOption.get!
  for index in [:peers.size], (client, peer, task) in peers do
    match index with
    | 0 => takeSendFrame peer message
    | 1 => takeSendFrame peer close
    | 2 => Connection.requestAbort client
    | _ =>
      IO.cancel task
      -- Send immediately, before the next cancellation scan.
      takeSendFrame peer message
  for index in [:peers.size], (client, _, task) in peers do
    expect (← Async.block (awaitTaskFinished task 250)) s!"receive {index} missed its wakeup"
    let result ← AsyncTask.block task
    match index with
    | 0 => expect (result matches .ok (some (.message _))) "missed message"
    | 1 => expect (result matches .ok (some (.close _))) "missed Close"
    | _ =>
      expect (result matches .error { kind := .cancelled, .. }) "missed cancellation"
      if index > 2 then
        expect ((← Async.block (Connection.receive client)) matches .ok (some (.message _)))
          "cancelled receive consumed a racing message"
    if index != 1 then Connection.requestAbort client
    discard <| Async.block (Connection.wait client)
  expect (← Connection.pendingCancellations.atomically do pure (← get).active.isEmpty)
    "completed receives remained registered"
where
  takeSendFrame (peer : Transport.ByteStream) (bytes : ByteArray) : IO Unit := do
    expect (← Async.block (peer.send bytes)).isOk "failed to signal waiting receiver"

def suspendedSendTest : IO Unit := do
  let transport ← link
  let release ← IO.Promise.new
  let suspended := { transport.client with
    sendImpl := fun bytes => do
      transport.clientWire.modify (·.push bytes)
      discard <| Async.ofTask release.result?
      pure (.ok ()) }
  let client ← takeStart "suspended send" (← Connection.start .client suspended)
  let send := fun (i : Nat) =>
    Async.toIO (Connection.sendBinary client (ByteArray.mk #[i.toUInt8]))
  let pending ← try
    let initial ← (Array.range 4).mapM send
    let baseline ← warmedThreadCount do
      let waiting ← client.runtime.state.atomically do pure (← get).sendWaiters.size
      pure (waiting == initial.size - 2 && (← transport.clientWire.get).size == 1)
    let pending := initial ++ (← (Array.range 36).mapM fun i => send (initial.size + i))
    IO.sleep 50
    let parked ← client.runtime.state.atomically do pure (← get).sendWaiters
    -- One request is with the writer and one is queued. The rest should keep
    -- their original admission promises across cancellation scans.
    expect (parked.size == pending.size - 2 && (← transport.clientWire.get).size == 1)
      "suspended writer did not hold back the remaining sends"
    IO.sleep 80
    checkThreadGrowth "pending sends" baseline
    for (_, ready) in parked do
      expect (!(← ready.isResolved)) "send admission woke without available space"
    for task in pending do
      expect ((← IO.getTaskState task) == .waiting) "suspended send did not park"
    pure pending
  finally
    release.resolve ()
  for task in pending do
    expect (← Async.block (awaitTaskFinished task 250)) "send missed its wakeup"
    takeSend "resumed send" (← AsyncTask.block task)
  expect ((← transport.clientWire.get).size == pending.size) "resuming sends lost or duplicated writes"
  expect (← Connection.pendingCancellations.atomically do pure (← get).active.isEmpty)
    "completed sends remained registered"
  Connection.requestAbort client
  discard <| Async.block (Connection.wait client)

def cancelledReceiveDoesNotConsumeTest : IO Unit := Async.block do
  let transport ← link
  let client ← takeStart "receive cancellation client"
    (← Connection.start .client transport.client)
  let server ← takeStart "receive cancellation server"
    (← Connection.start .server transport.server)
  let cancellation ← Std.CancellationToken.new
  let waiting ← Async.toIO (Connection.receiveWithCancellation server cancellation)
  Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 5)
  cancellation.cancel
  match ← Async.ofAsyncTask waiting with
  | .error error =>
      expect (error.kind == .cancelled) "cancelled receive returned the wrong error"
  | .ok _ => throw (IO.userError "blocked receive ignored cancellation")
  takeSend "post-cancellation send" (← Connection.sendText client "still visible")
  match ← takeReceive "post-cancellation receive" (← Connection.receive server) with
  | some (.message message) =>
      expect (message.data == "still visible".toUTF8)
        "cancelled receive consumed the next event"
  | _ => throw (IO.userError "next receive did not observe the post-cancellation event")

  for index in [0:12] do
    let forced ← Async.toIO (Connection.receive server)
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 2)
    IO.cancel forced
    expect (← awaitTaskFinished forced 250)
      s!"force-cancelled receive worker {index} did not retire"
    match ← Async.ofAsyncTask forced with
    | .error error =>
        expect (error.kind == .cancelled)
          s!"force-cancelled receive worker {index} returned the wrong error"
    | .ok _ => throw (IO.userError s!"force-cancelled receive worker {index} succeeded")
    let payload := s!"also visible {index}"
    takeSend "post-forced-cancellation send" (← Connection.sendText client payload)
    match ← takeReceive "post-forced-cancellation receive" (← Connection.receive server) with
    | some (.message message) =>
        expect (message.data == payload.toUTF8)
          s!"force-cancelled receive worker {index} consumed the next event"
    | _ => throw (IO.userError
        s!"receive after forced cancellation {index} lost its next event")
  discard <| Connection.close client
  discard <| Connection.wait server

def fragmentedCloseRaceTest (stall := false) : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 2)
  let capture ← IO.mkRef #[]
  let firstWrite ← IO.Promise.new
  let releaseFirst ← IO.Promise.new
  let closeWritten ← IO.Promise.new
  let writeIndex ← IO.mkRef 0
  let stream : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => do
      let value ← await (← inbound.recv)
      pure (.ok value)
    sendImpl := fun bytes => do
      capture.modify (fun writes => writes.push bytes)
      let index ← writeIndex.modifyGet fun index => (index, index + 1)
      if index == 0 then
        discard <| firstWrite.resolve ()
        discard <| Async.ofTask releaseFirst.result?
      if !bytes.isEmpty && (bytes[0]! &&& 0x0f) == 0x08 then
        discard <| closeWritten.resolve ()
      pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := closeChannel inbound
    retireImpl := fun _ => pure ()
  }
  let client ← takeStart "fragmented close client" (← Connection.start .client stream {
    fragmentSize := 1, closeTimeoutMs := 100, retireTimeoutMs := 20
  })
  let dataTask ← Async.toIO (Connection.sendText client "fragmented")
  discard <| Async.ofTask firstWrite.result?
  if stall then
    -- The next fragment services the buffered Close inside sendData.
    try
      let closing ← Async.toIO (Connection.close client)
      expect (← Internal.waitTaskWithin client.owner 500) "first fragment prevented retirement"
      expect ((← Async.ofAsyncTask closing) matches .error { kind := .timeout, .. })
        "Close behind the first fragment did not time out"
    finally
      releaseFirst.resolve ()
    discard <| Async.ofAsyncTask client.writer
    expect ((← capture.get).size == 1) "writer sent a Close or another fragment after retirement"
    return
  let pingTask ← Async.toIO (Connection.ping client "must-not-follow-close".toUTF8)
  Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 5)
  let releaseTask ← Async.toIO do
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 5)
    discard <| releaseFirst.resolve ()
  let peerTask ← Async.toIO do
    discard <| Async.ofTask closeWritten.result?
    let wire := (Frame.encode .server none {
      opcode := .close, payload := ByteArray.mk #[0x03, 0xe8] }).toOption.get!
    discard <| await (← inbound.send wire)
  let startedAt ← IO.monoMsNow
  let result ← Connection.close client
  let elapsed := (← IO.monoMsNow) - startedAt
  match result with
  | .ok termination =>
      expect (termination.kind == .clean) "fragment-interrupt Close was not clean"
  | .error error => throw (IO.userError s!"fragment-interrupt Close: {error.message}")
  expect (elapsed < 500) "peer Close waited past the written local Close"
  try discard <| Async.ofAsyncTask dataTask catch _ => pure ()
  match ← Async.ofAsyncTask pingTask with
  | .error error =>
      expect (error.kind == .closed) "control queued before Close returned the wrong error"
  | .ok _ => throw (IO.userError "control queued before Close was written after Close")
  try discard <| Async.ofAsyncTask releaseTask catch _ => pure ()
  try discard <| Async.ofAsyncTask peerTask catch _ => pure ()
  let writes ← capture.get
  let closeCount := writes.foldl (fun count bytes =>
    if !bytes.isEmpty && (bytes[0]! &&& 0x0f) == 0x08 then count + 1 else count) 0
  let pingCount := writes.foldl (fun count bytes =>
    if !bytes.isEmpty && (bytes[0]! &&& 0x0f) == 0x09 then count + 1 else count) 0
  expect (closeCount == 1) "fragment interruption wrote more than one local Close"
  expect (pingCount == 0) "writer emitted a control frame after Close ownership"

def pongAfterLocalCloseTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 4)
  let outbound ← Std.CloseableChannel.new (some 8)
  let capture ← IO.mkRef #[]
  let client ← takeStart "post-Close Ping client" (← Connection.start .client
    (stream inbound outbound capture) { closeTimeoutMs := 500, retireTimeoutMs := 20 })
  let closing ← Async.toIO (Connection.close client)
  unless ← awaitWriteCount capture 1 250 do
    Connection.requestAbort client
    try discard <| Async.ofAsyncTask closing catch _ => pure ()
    throw (IO.userError "local Close was not written")
  let pingPayload := "after-close".toUTF8
  let pingWire := (Frame.encode .server none {
    opcode := .ping, payload := pingPayload
  }).toOption.get!
  discard <| await (← inbound.send pingWire)
  unless ← awaitWriteCount capture 2 250 do
    Connection.requestAbort client
    try discard <| Async.ofAsyncTask closing catch _ => pure ()
    throw (IO.userError "Ping after local Close did not produce a Pong")
  let closeWire := (Frame.encode .server none {
    opcode := .close, payload := ByteArray.mk #[0x03, 0xe8]
  }).toOption.get!
  discard <| await (← inbound.send closeWire)
  match ← Async.ofAsyncTask closing with
  | .error error => throw (IO.userError s!"post-Close Ping handshake: {error.message}")
  | .ok termination =>
      expect (termination.kind == .clean)
        "Ping after local Close changed clean termination"
  let writes ← capture.get
  let mut decoder := Frame.Decoder.new .server
  let mut frames : Array Frame.Frame := #[]
  for wire in writes do
    let (next, decoded) ← match decoder.feed wire with
      | .ok result => pure result
      | .error error => throw (IO.userError s!"decode post-Close control: {error.message}")
    decoder := next
    frames := frames.append decoded
  expect (frames.size == 2 && frames[0]!.opcode == .close &&
      frames[1]!.opcode == .pong && frames[1]!.payload == pingPayload)
    "post-Close Ping was not answered exactly once after the local Close"

def forcedAdmissionCancellationTest : IO Unit := Async.block do
  let inbound ← Std.CloseableChannel.new (some 1)
  let capture ← IO.mkRef #[]
  let firstWrite ← IO.Promise.new
  let releaseFirst ← IO.Promise.new
  let writeIndex ← IO.mkRef 0
  let stream : Transport.ByteStream := {
    version := .http1
    recvImpl := fun _ => do
      let value ← await (← inbound.recv)
      pure (.ok value)
    sendImpl := fun bytes => do
      capture.modify (fun writes => writes.push bytes)
      let index ← writeIndex.modifyGet fun index => (index, index + 1)
      if index == 0 then
        discard <| firstWrite.resolve ()
        discard <| Async.ofTask releaseFirst.result?
      pure (.ok ())
    finishSendImpl := fun _ => pure (.ok ())
    abortImpl := closeChannel inbound
    retireImpl := fun _ => pure ()
  }
  let client ← takeStart "admission cancellation client"
    (← Connection.start .client stream { retireTimeoutMs := 20 })
  let first ← Async.toIO (Connection.sendText client "first")
  discard <| Async.ofTask firstWrite.result?
  -- The transport proves this request was admitted and transferred to the
  -- writer. Cancelling its observer must retire that worker without retracting
  -- the connection-owned write or releasing its permit a second time.
  IO.cancel first
  expect (← awaitTaskFinished first 250)
    "force-cancelled admitted-send observer did not retire"
  match ← Async.ofAsyncTask first with
  | .error error =>
      expect (error.kind == .cancelled)
        "force-cancelled admitted-send observer returned the wrong error"
  | .ok _ => throw (IO.userError "force-cancelled admitted-send observer succeeded")
  let second ← Async.toIO (Connection.sendText client "second")
  Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 10)
  for index in [0:12] do
    let ghost ← Async.toIO (Connection.sendText client s!"ghost {index}")
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 2)
    IO.cancel ghost
    expect (← awaitTaskFinished ghost 250)
      s!"force-cancelled admission worker {index} did not retire"
    match ← Async.ofAsyncTask ghost with
    | .error error =>
        expect (error.kind == .cancelled)
          s!"force-cancelled admission worker {index} returned the wrong error"
    | .ok _ => throw (IO.userError
        s!"force-cancelled admission worker {index} acquired admission")
  discard <| releaseFirst.resolve ()
  expect (← awaitTaskFinished second 250) "second admitted send did not finish"
  takeSend "second admitted send" (← Async.ofAsyncTask second)
  let probe ← Async.toIO (Connection.sendText client "probe")
  expect (← awaitTaskFinished probe 250)
    "admission was not released after force-cancelled waiters"
  takeSend "post-cancellation admission probe" (← Async.ofAsyncTask probe)
  let writes ← capture.get
  expect (writes.size == 3) "force-cancelled admission waiter later emitted a frame"
  Connection.requestAbort client
  discard <| Connection.wait client

def cooperativeBatchTest : IO Unit := Async.block do
  let transport ← link
  let config : Connection.Config := { fragmentSize := 3 }
  let client ← takeStart "cooperative client" (← Connection.start .client transport.client config)
  let server ← takeStart "cooperative server" (← Connection.start .server transport.server config)
  let active ← Std.CancellationToken.new
  let cancelled ← Std.CancellationToken.new
  cancelled.cancel
  for (sender, receiver, capture) in #[
      (client, server, transport.clientWire), (server, client, transport.serverWire)] do
    expect (← Connection.tryReceiveCooperatively receiver active).isNone
      "idle cooperative probe reported an event"
    let texts := #["", "fragmented 🦀", "tail"]
    takeSend "text batch" (← Connection.sendTextBatchCooperatively sender texts)
    expect ((← capture.get).size == 1) "batch did not use one transport write"
    match ← Connection.tryReceiveCooperatively receiver cancelled with
    | some (.error error) => expect (error.kind == .cancelled) "wrong probe cancellation error"
    | _ => throw (IO.userError "cancelled probe consumed a batch event")
    for text in texts do
      match ← takeReceive "batch event" (← Connection.receiveCooperatively receiver active) with
      | some (.message message) =>
          expect (message.kind == .text && message.data == text.toUTF8) "batch lost a message boundary"
      | _ => throw (IO.userError "missing text from batch")
    match ← Connection.sendTextBatchCooperatively sender (Array.replicate 65 "") with
    | .error error => expect (error.kind == .invalidArgument) "wrong batch budget error"
    | .ok _ => throw (IO.userError "over-budget batch succeeded")
    expect ((← capture.get).size == 1) "rejected batch wrote a prefix"
    takeSend "individual fallback" (← Connection.sendTextCooperatively sender "ok")
    match ← takeReceive "fallback event" (← Connection.receiveCooperatively receiver active) with
    | some (.message message) => expect (message.data == "ok".toUTF8) "fallback text changed"
    | _ => throw (IO.userError "individual fallback did not reach peer")
  discard <| Connection.close client
  discard <| Connection.wait server

public def main (args : List String) : IO Unit := do
  -- Exit immediately after the last WebSocket operation, with no other tests
  -- to keep the task manager alive through the next cancellation scan.
  if args == ["--exit-after-close"] then return ← cleanPairTest
  if args == ["--failure-close-deadline"] then
    preemptedWriteRetirementTest
    failureCloseDeadlineTest
    blockingPongDeadlineTest (reserved := true)
    blockingPongDeadlineTest (reserved := false)
    blockingEchoDeadlineTest
    blockingFinishSendTest (yieldFirst := false)
    return ← blockingFinishSendTest (yieldFirst := true)
  let exe ← IO.appPath
  let deadline ← IO.Process.output {
    cmd := exe.toString, args := #["--failure-close-deadline"],
    env := #[("LEAN_NUM_THREADS", some "1")] }
  expect (deadline.exitCode == 0) s!"failure Close deadline test failed: {deadline.stderr}"
  retirementWakesWriteTest
  preloadedCloseDeadlineTest (synchronous := false)
  preloadedCloseDeadlineTest (synchronous := true)
  for i in [:12] do
    let child ← IO.Process.output { cmd := exe.toString, args := #["--exit-after-close"] }
    expect (child.exitCode == 0) s!"close and exit {i} failed ({child.exitCode}): {child.stderr}"
  timeoutTest
  shutdownFailureTest
  cancelledCloseAdmissionTest
  blockingRetirementTimeoutTest (yieldFirst := false)
  blockingRetirementTimeoutTest (yieldFirst := true)
  finalEventBeforeEofTest
  stalledEofRetirementTest
  compressionTest
  truncatedCompressionTest
  invalidOutboundTest
  closeStopsSameChunkTest
  validPrefixBeforeProtocolFailureTest
  echoBeforeProtocolFailureTest
  abortDuringProtocolHandoffTest
  closeDuringProtocolHandoffTest
  closeDuringAutomaticPongTest (stall := false)
  closeDuringAutomaticPongTest (stall := true)
  closeDuringAutomaticPongTest (stall := true) (throwOnAbort := true)
  separateReadFailureTest
  incrementalUtf8FailureTest
  incomingBackpressureTest
  cancellationWatcherTest
  idleReceiveTest
  suspendedSendTest
  cancelledReceiveDoesNotConsumeTest
  fragmentedCloseRaceTest
  fragmentedCloseRaceTest (stall := true)
  pongAfterLocalCloseTest
  forcedAdmissionCancellationTest
  cooperativeBatchTest
  IO.println "connection lifecycle tests passed"
