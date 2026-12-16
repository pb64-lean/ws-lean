module

import Std.Async.TCP
import all Http2.Tls.Session
import Ws.Client
import Ws.Server
import Ws.Transport.Plain

open Std
open Std.Async
open Std.Net
open Ws

def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def loopback (port : UInt16) : SocketAddress :=
  .v4 { addr := IPv4Addr.ofParts 127 0 0 1, port }

def portOf (address : SocketAddress) : UInt16 :=
  match address with
  | .v4 address => address.port
  | .v6 address => address.port

def endpointAt (port : UInt16) : IO Endpoint :=
  match Endpoint.parse s!"ws://127.0.0.1:{port}/echo?mapping=integration" with
  | .ok endpoint => pure endpoint
  | .error error => throw (IO.userError error.message)

def secureEndpointAt (port : UInt16) (host := "localhost") : IO Endpoint :=
  match Endpoint.parse s!"wss://{host}:{port}/echo?mapping=integration" with
  | .ok endpoint => pure endpoint
  | .error error => throw (IO.userError error.message)

/- Public Ed25519 test keys and directly trusted loopback certificates (2020–2120).
The two server certificates share a key. Only the first has IP SANs in
addition to localhost. The separate client has only clientAuth. -/
def testSigningKeyBase64 : String :=
  "Rxdhl02hKTiXfsobQMwOo9bpxSiXZIoWYWgeiP0x9L4="

def testCertificatePem := "
-----BEGIN CERTIFICATE-----
MIIBiDCCATqgAwIBAgIBATAFBgMrZXAwGTEXMBUGA1UEAwwOd3MtdGVzdC1zZXJ2
ZXIwIBcNMjAwMTAxMDAwMDAwWhgPMjEyMDAxMDEwMDAwMDBaMBkxFzAVBgNVBAMM
DndzLXRlc3Qtc2VydmVyMCowBQYDK2VwAyEAWeBviUK1P/ftTDjfz6sWM7/JrzgI
/SP6YzUvbt8CIpajgaQwgaEwHQYDVR0OBBYEFJ0bGqxktgq1mrnkytFim2FHMzoW
MB8GA1UdIwQYMBaAFJ0bGqxktgq1mrnkytFim2FHMzoWMA4GA1UdDwEB/wQEAwIH
gDATBgNVHSUEDDAKBggrBgEFBQcDATAMBgNVHRMBAf8EAjAAMCwGA1UdEQQlMCOC
CWxvY2FsaG9zdIcEfwAAAYcQAAAAAAAAAAAAAAAAAAAAATAFBgMrZXADQQDFavwl
LKNyaLA/G6jrvnT6xfWsw1SCktNK1EhMtiZxxPeprJZRGH+1AJLBgnG5ns0lO8hJ
ZVJt0jNFz91VEWkE
-----END CERTIFICATE-----
"

def dnsOnlyCertificatePem := "
-----BEGIN CERTIFICATE-----
MIIBRjCB+aADAgECAgEDMAUGAytlcDAWMRQwEgYDVQQDDAt3cy10ZXN0LWRuczAg
Fw0yMDAxMDEwMDAwMDBaGA8yMTIwMDEwMTAwMDAwMFowFjEUMBIGA1UEAwwLd3Mt
dGVzdC1kbnMwKjAFBgMrZXADIQBZ4G+JQrU/9+1MON/PqxYzv8mvOAj9I/pjNS9u
3wIilqNqMGgwDgYDVR0PAQH/BAQDAgeAMBMGA1UdJQQMMAoGCCsGAQUFBwMBMAwG
A1UdEwEB/wQCMAAwFAYDVR0RBA0wC4IJbG9jYWxob3N0MB0GA1UdDgQWBBSdGxqs
ZLYKtZq55MrRYpthRzM6FjAFBgMrZXADQQCAhLcmaOMsZAEUHXA8x5Pwssimk2Be
4F/9TEhw5b7ewa3UsLKynbDW/lgDvcvXVCSHojgMOO+3LGc2cq4DXgIN
-----END CERTIFICATE-----
"

def clientCertificatePem := "
-----BEGIN CERTIFICATE-----
MIIBWDCCAQqgAwIBAgIBAjAFBgMrZXAwGTEXMBUGA1UEAwwOd3MtdGVzdC1jbGll
bnQwIBcNMjAwMTAxMDAwMDAwWhgPMjEyMDAxMDEwMDAwMDBaMBkxFzAVBgNVBAMM
DndzLXRlc3QtY2xpZW50MCowBQYDK2VwAyEA6kpsY+KcUgq+9VB7Ey7F+ZVHdq6+
vnuSQh7qaRRG0iyjdTBzMB0GA1UdDgQWBBRMXs5AI6A0HuKs/8xNFxVKhU8C5TAf
BgNVHSMEGDAWgBRMXs5AI6A0HuKs/8xNFxVKhU8C5TAOBgNVHQ8BAf8EBAMCB4Aw
EwYDVR0lBAwwCgYIKwYBBQUHAwIwDAYDVR0TAQH/BAIwADAFBgMrZXADQQD2Ip1U
sKLdVT0mDCkefir7xOI1rmy6EWWeMs2L+JQm52nXGSgJC0/AV++3D7gnie/sk9zl
CwlCRrcOK9tBHBsO
-----END CERTIFICATE-----
"

def requireFixture (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

def clientIdentity : IO Tls.Identity := do
  let chain ← requireFixture (TLS13.X509.PEM.decodeCertificates clientCertificatePem)
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  requireFixture (Tls.Identity.create chain ⟨Array.replicate 32 7⟩ .clientAuth now)

def clientAuth : IO Tls.Server.ClientAuthPolicy := do
  pure {
    trustStore := ← requireFixture (TLS13.X509.Chain.TrustStore.decodePEM clientCertificatePem)
    now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  }

def decodeFixture (label value : String) : IO ByteArray :=
  match Base64.decodeCanonical value with
  | .ok bytes => pure bytes
  | .error error => throw (IO.userError s!"invalid {label}: {error.message}")

def tlsServerConfig (protocols : List String) (pem := testCertificatePem) : IO Tls.Server.Config := do
  let entropy ← HaclStar.Random.bytes 64
  pure {
    serverRandom := entropy.extract 0 32
    x25519Private := entropy.extract 32 64
    certificateChain := ← requireFixture (TLS13.X509.PEM.decodeCertificates pem)
    signingKey := .ed25519 (← decodeFixture "test signing key" testSigningKeyBase64)
    alpnProtocols := protocols
  }

partial def receiveMessage (connection : Connection.Connection) :
    Async Message.Message := do
  match ← Connection.receive connection with
  | .ok (some (.message message)) => pure message
  | .ok (some (.ping _)) | .ok (some (.pong _)) => receiveMessage connection
  | .ok (some (.close _)) => throw (IO.userError "peer closed before sending the echo")
  | .ok none => throw (IO.userError "peer ended before sending the echo")
  | .error error => throw (IO.userError error.message)

def echoApplication (session : Server.Session) : Async Unit := do
  let message ← receiveMessage session.connection
  match ← Connection.send session.connection message with
  | .error error => throw (IO.userError error.message)
  | .ok _ => pure ()
  let mut closing := false
  while !closing do
    match ← Connection.receive session.connection with
    | .ok (some (.close _)) | .ok none => closing := true
    | .ok (some _) => pure ()
    | .error error => throw (IO.userError error.message)

def selectedProtocol : IO Handshake.Subprotocol :=
  match Handshake.Subprotocol.parse "lean.echo.v1" with
  | .ok protocol => pure protocol
  | .error error => throw (IO.userError error.message)

def policy (protocol : Handshake.Subprotocol) : Server.Policy := fun request => do
  expect (request.target == "/echo?mapping=integration")
    "server observed the wrong request target"
  expect (request.subprotocols.contains protocol)
    "server did not observe the offered subprotocol"
  pure (.accept {
    subprotocol? := some protocol
    compression := {
      enabled := true
      serverNoContextTakeover := true
      clientNoContextTakeover := true
    }
  })

def exerciseClient (endpoint : Endpoint) (versionPolicy : Client.VersionPolicy)
    (expectedVersion : Transport.Version) (protocol : Handshake.Subprotocol)
    (security : Client.Security := {}) : IO Unit := do
  let connected ← match ← Client.connect {
      endpoint
      versionPolicy
      subprotocols := #[protocol]
      compression? := some {
        serverNoContextTakeover := true
        clientNoContextTakeover := true
        clientMaxWindowBits := .any
      }
      connection := { compressionThreshold := 0 }
      security
    } with
  | .ok connected => pure connected
  | .error error => throw (IO.userError s!"client opening failed: {error.message}")
  expect (connected.version == expectedVersion) "client selected the wrong HTTP mapping"
  expect (connected.subprotocol? == some protocol) "subprotocol negotiation did not round-trip"
  expect connected.compression?.isSome "permessage-deflate was not negotiated"
  let payload := "public API integration payload"
  match ← Async.block (Connection.sendText connected.connection payload) with
  | .error error => throw (IO.userError s!"client send failed: {error.message}")
  | .ok _ => pure ()
  let echoed ← Async.block (receiveMessage connected.connection)
  expect (echoed.kind == .text && echoed.data == payload.toUTF8 && !echoed.compressed)
    "public API echo changed the message"
  match ← Async.block (Connection.close connected.connection) with
  | .error error => throw (IO.userError s!"client close failed: {error.message}")
  | .ok termination => expect (termination.kind == .clean) "client close was not clean"

def http1Integration : IO Unit := do
  let protocol ← selectedProtocol
  let listener ← Std.Async.TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 8
  listener.noDelay
  let address ← listener.getSockName
  let serverTask ← Async.toIO do
    let socket ← listener.accept
    let stream ← Transport.Plain.ofSocket socket
    match ← Server.handleHttp1 stream (policy protocol) echoApplication with
    | .ok _ => pure ()
    | .error error => throw (IO.userError s!"HTTP/1 server failed: {error.message}")
  exerciseClient (← endpointAt (portOf address)) .http1Only .http1 protocol
  Async.block (Async.ofAsyncTask serverTask)

/-- The real Plain writer needs a worker to settle after abort. Reporting
expiry must remain independent of that worker, even with a buffered request. -/
def plainOpeningDeadlineTest : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 1
  let address ← listener.getSockName
  let peer ← TCP.Socket.Client.mk
  Async.block (peer.connect address)
  let stream ← Transport.Plain.ofSocket (← Async.block listener.accept)
  let .ok offer := Handshake.Http1.ClientOffer.create (← endpointAt (portOf address))
      "the sample nonce".toUTF8 | throw (IO.userError "invalid Upgrade fixture")
  let .ok wire := Handshake.Http1.buildClientRequest offer
    | throw (IO.userError "could not encode Upgrade request")
  let stream ← Transport.Http1.withInitialInbound stream wire
  let blocking ← IO.mkRef false
  let policy : Server.Policy := fun _ => do
    Std.Async.sleep 1
    blocking.set true
    IO.sleep 200
    blocking.set false
    pure (.accept {})
  let reports ← IO.mkRef (#[] : Array (Server.ErrorKind × Nat))
  let start ← IO.monoMsNow
  let task ← Async.toIO (Server.handleHttp1 stream policy echoApplication {
    openingTimeoutMs := 20
    onError := fun error => do
      let elapsed := (← IO.monoMsNow) - start
      reports.modify (·.push (error.kind, elapsed))
  })
  let result ← AsyncTask.block task
  let elapsed := (← IO.monoMsNow) - start
  let #[(.timeout, reported)] ← reports.get
    | throw (IO.userError "expected exactly one HTTP/1 opening timeout")
  IO.println s!"Plain HTTP/1 deadline 20 ms, onError {reported} ms, handler {elapsed} ms"
  expect ((result matches .error { kind := .timeout, .. }) && (← blocking.get) &&
    15 ≤ reported && reported ≤ elapsed && elapsed ≤ 30) "late Plain opening timeout"
  -- Retirement still owns shutdown. The peer should see EOF without a 101.
  let eof ← Async.toIO (peer.recv? 1)
  expect (← Async.block (Ws.Internal.waitTaskWithin eof 1000)) "Plain shutdown stalled"
  expect (← AsyncTask.block eof).isNone "expired opening wrote a response"

def http2Integration : IO Unit := do
  let protocol ← selectedProtocol
  let handler ← match Server.extendedConnectHandler (policy protocol) echoApplication with
  | .ok handler => pure handler
  | .error error => throw (IO.userError s!"HTTP/2 handler setup failed: {error.message}")
  let server ← Http2.Server.serveApplications {
    extendedConnect := some handler
  } { address := Http2.Server.loopback 0 }
  try
    exerciseClient (← endpointAt (portOf server.localAddress)) .http2Only .http2 protocol
  finally
    Http2.Server.shutdown server
    Http2.Server.wait server (some 3000)

def tlsBindAddress (host : String) : SocketAddress :=
  if host == "[::1]" then
    .v6 { addr := IPv6Addr.ofParts 0 0 0 0 0 0 0 1, port := 0 }
  else loopback 0

def tlsListener (bindAddress := loopback 0) : IO TCP.Socket.Server := do
  let listener ← Std.Async.TCP.Socket.Server.mk
  listener.bind bindAddress
  listener.listen 8
  listener.noDelay
  pure listener

def acceptTls (config : Tls.Server.Config) (bindAddress := loopback 0)
    (writerLimits : Http2.WriterLimits := {}) :
    IO (SocketAddress × AsyncTask (Http2.Tls.ServerSession × ByteArray)) := do
  let listener ← tlsListener bindAddress
  let task ← Async.toIO do
    let socket ← listener.accept
    try Http2.Tls.ServerSession.establishWithLeftover socket config (writerLimits := writerLimits)
    catch error =>
      try socket.shutdown catch _ => pure ()
      throw error
  pure (← listener.getSockName, task)

def serveSecureHttp1 (protocol : Handshake.Subprotocol) (session : Http2.Tls.ServerSession)
    (initialInbound : ByteArray) : Async Unit := do
  let stream ← Transport.Tls.ofServerSession session initialInbound
  match ← Server.handleHttp1 stream (policy protocol) echoApplication (context := {
      scheme := "https"
    }) with
  | .ok _ => pure ()
  | .error error => throw (IO.userError s!"secure HTTP/1 server failed: {error.message}")

def secureHttp1Integration (versionPolicy : Client.VersionPolicy)
    (host : String) (alpn : Option String) : IO Unit := do
  let protocol ← selectedProtocol
  let pem := if host == "localhost" then dnsOnlyCertificatePem else testCertificatePem
  let (address, accepted) ← acceptTls (← tlsServerConfig alpn.toList pem) (tlsBindAddress host)
  let serverTask ← Async.toIO do
    let (session, initialInbound) ← Async.ofAsyncTask accepted
    expect ((← session.alpnSelected) == alpn)
      "secure HTTP/1 server negotiated the wrong ALPN protocol"
    let expectedSni := if host == "localhost" then some host else none
    expect ((← session.peerServerName) == expectedSni) s!"unexpected SNI for {host}"
    serveSecureHttp1 protocol session initialInbound
  exerciseClient (← secureEndpointAt (portOf address) host) versionPolicy .http1 protocol {
    trust := .pem pem
  }
  Async.block (Async.ofAsyncTask serverTask)

def secureHttp2Integration (identity : Tls.Identity) : IO Unit := do
  let protocol ← selectedProtocol
  let handler ← match Server.extendedConnectHandler (policy protocol) echoApplication with
  | .ok handler => pure handler
  | .error error => throw (IO.userError s!"secure HTTP/2 handler setup failed: {error.message}")
  let server ← Http2.Server.serveTlsApplications {
    extendedConnect := some handler
  } {
    certificateChain := ← requireFixture (TLS13.X509.PEM.decodeCertificates testCertificatePem)
    signingKey := ← decodeFixture "test signing key" testSigningKeyBase64
    clientAuth := some (← clientAuth)
  } { address := Http2.Server.loopback 0 }
  try
    exerciseClient (← secureEndpointAt (portOf server.localAddress))
      .http2Only .http2 protocol { trust := .pem testCertificatePem, identity := some identity }
  finally
    Http2.Server.shutdown server
    Http2.Server.wait server (some 3000)

def secureHttp1RetryTest (identity : Tls.Identity) : IO Unit := do
  let listener ← tlsListener
  let protocol ← selectedProtocol
  let authenticate := fun (expected : String) => do
    let config ← tlsServerConfig ["h2", "http/1.1"]
    let socket ← listener.accept
    let (session, leftover) ← Http2.Tls.ServerSession.establishWithLeftover socket
      { config with clientAuth := some (← clientAuth) }
    expect ((← session.alpnSelected) == some expected) s!"expected {expected} during WSS retry"
    expect ((← session.verifiedPeerChain?).any (·.leaf.tbsCertificate.serialNumber == 2))
      s!"missing authenticated client identity on {expected}"
    pure (session, leftover)
  let serverTask ← Async.toIO do
    let (h2, _) ← authenticate "h2"
    try
      -- Default SETTINGS omit ENABLE_CONNECT_PROTOCOL, forcing a fresh
      -- connection where the same server must now select HTTP/1.1.
      let state := Http2.Connection.initial .server
      let settings ← requireFixture ((Http2.Connection.initialWireBytes state).mapError (·.message))
      h2.sendAcknowledged settings
      while (← h2.recvApp).isSome do pure ()
    finally
      h2.close
    let (http1, leftover) ← authenticate "http/1.1"
    serveSecureHttp1 protocol http1 leftover
  exerciseClient (← secureEndpointAt (portOf (← listener.getSockName)) "127.0.0.1")
    .negotiate .http1 protocol { trust := .pem testCertificatePem, identity := some identity }
  Async.block (Async.ofAsyncTask serverTask)

/-- Inspect the complete reply before the server engine can discard records
preceding a fatal alert. Any handshake bytes can disclose client credentials. -/
partial def inspectRejection (socket : TCP.Socket.Client) (config : Tls.Server.Config)
    (alpn : Option String) (alert : UInt8) : Async Unit := do
  let mut state := Tls.Server.start config
  while state.phase != .waitingClientFinished do
    let some chunk ← socket.recv? 97 | throw (IO.userError "missing ClientHello")
    let output ← requireFixture ((Tls.Server.feed state chunk).mapError toString)
    unless output.wireBytes.isEmpty do socket.send output.wireBytes
    state := output.state
  let mut transcript := state.transcript
  let mut requested := false
  while !transcript.isEmpty do
    let (message, rest) ← requireFixture (Tls.Handshake.decodeOne transcript)
    if message.msgType == Tls.Handshake.certificateRequestType then requested := true
    transcript := rest
  expect (requested && state.alpnSelected == alpn) "unexpected server authentication flight"
  let some keys := state.readKeys? | throw (IO.userError "missing client handshake keys")
  let mut wire := state.decoder.buffered
  repeat
    let some chunk ← socket.recv? 13 | break
    wire := wire ++ chunk
  let (rest, records) ← requireFixture ((Tls.Record.decodeBuffered wire #[]).mapError toString)
  expect rest.isEmpty "truncated TLS rejection"
  let #[record] := records.filter fun r => !(r.contentType == .changeCipherSpec && r.fragment == ⟨#[1]⟩)
    | throw (IO.userError "expected a single fatal alert without a client Certificate flight")
  let (_, clear) ← requireFixture ((Tls.Record.«open» keys record).mapError toString)
  expect (clear.contentType == .alert && clear.fragment == ⟨#[2, alert]⟩)
    s!"expected fatal TLS alert {alert} without client credentials"

def tlsRejectionTest (identity : Tls.Identity) (host pem : String) (alpn : Option String)
    (message : String) (alert : UInt8) : IO Unit := do
  let config ← tlsServerConfig alpn.toList pem
  let listener ← tlsListener (tlsBindAddress host)
  let accepted ← Async.toIO do
    let socket ← listener.accept
    try
      inspectRejection socket { config with clientAuth := some (← clientAuth) } alpn alert
    finally
      try socket.shutdown catch _ => pure ()
  let result ← Client.connect {
    endpoint := ← secureEndpointAt (portOf (← listener.getSockName)) host
    versionPolicy := .http2Only
    security := { trust := .pem pem, identity := some identity }
  }
  let .error error := result | throw (IO.userError s!"expected TLS rejection for {host}")
  expect (error.kind == .tls && error.message.contains message)
    s!"unexpected TLS rejection for {host}: {error.message}"
  Async.block (Async.ofAsyncTask accepted)

inductive AfterFinished where
  | response
  | splitResponse
  | splitTicket
  | close
  deriving BEq

/-- Coalesce a record with the server Finished. For split records, wait for
the client's Finished before sending anything past the first two bytes. -/
def inspectFirstRequest (socket : TCP.Socket.Client) (config : Tls.Server.Config)
    (scenario : AfterFinished) : Async Unit := do
  let mut state := Tls.Server.start config
  let mut suffix := ByteArray.empty
  while state.phase != .waitingClientFinished do
    let some chunk ← socket.recv? 16384 | throw (IO.userError "missing ClientHello")
    let output ← IO.ofExcept (Tls.Server.feed state chunk)
    state := output.state
    let mut flight := output.wireBytes
    if state.phase == .waitingClientFinished then
      let some keys := state.writeKeys? | throw (IO.userError "missing server traffic keys")
      let (kind, payload) ← match scenario with
        | .response | .splitResponse => pure (Tls.Record.ContentType.applicationData, "HTTP/1.1 ".toUTF8)
        | .close => pure (.alert, ⟨#[1, 0]⟩)
        | .splitTicket =>
          let ticket ← requireFixture (Tls.Handshake.encodeNewSessionTicket 60 0 .empty "ticket".toUTF8)
          pure (.handshake, ticket.encoded)
      let (keys, record) ← IO.ofExcept (Tls.Record.«seal» keys kind payload)
      state := { state with writeKeys? := some keys }
      let split := if scenario == .splitResponse || scenario == .splitTicket then 2 else record.size
      flight := flight ++ record.extract 0 split
      suffix := record.extract split record.size
    unless flight.isEmpty do socket.send flight
  -- Feed one record at a time so a coalesced fatal alert cannot hide a GET.
  let mut buffered := ByteArray.empty
  repeat
    let some chunk ← socket.recv? 16384 | throw (IO.userError "missing HTTP/1 handoff outcome")
    let (rest, records) ← IO.ofExcept (Tls.Record.decodeBuffered (buffered ++ chunk) #[])
    buffered := rest
    for record in records do
      match Tls.Server.feed state (Tls.Record.encodeRawRecords #[record]) with
      | .error (.peerAlert 2 10) =>
          expect (scenario == .response || scenario == .splitResponse) "unexpected fatal alert"
          return
      | .error error => throw (IO.userError (toString error))
      | .ok output =>
        state := output.state
        if state.phase == .connected && !suffix.isEmpty then
          socket.send suffix
          suffix := .empty
        unless output.plaintext.isEmpty do
          expect (scenario == .splitTicket && output.plaintext.extract 0 4 == "GET ".toUTF8)
            "client sent GET despite unsolicited TLS data or closure"
          let response := "HTTP/1.1 403 Forbidden\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"
          let reply ← IO.ofExcept (Tls.Server.sealApplication state response.toUTF8)
          socket.send reply.wireBytes
          return
        if state.peerClosed then
          expect (scenario == .close) "expected a fatal unexpected_message alert"
          return

def http1TlsHandoffTest : IO Unit := do
  for scenario in [AfterFinished.response, .splitResponse, .splitTicket, .close] do
    let listener ← tlsListener
    let config ← tlsServerConfig ["http/1.1"]
    let server ← Async.toIO do
      let socket ← listener.accept
      try inspectFirstRequest socket config scenario
      finally try socket.shutdown catch _ => pure ()
    let result ← Client.connect {
      endpoint := ← secureEndpointAt (portOf (← listener.getSockName)) "127.0.0.1"
      versionPolicy := .http1Only
      security := { trust := .pem testCertificatePem }
    }
    Async.block (Async.ofAsyncTask server)
    let .error error := result | throw (IO.userError "unexpected HTTP/1 connection")
    let (kind, expected) := match scenario with
      | .splitTicket => (Client.ErrorKind.handshake, "403")
      | .close => (.tls, "peer closed before HTTP/1 request")
      | .response | .splitResponse => (.tls, "unsolicited TLS application data")
    expect (error.kind == kind && error.message.contains expected)
      s!"expected {expected}, got {error.message}"

def recvTls (stream : Transport.ByteStream) : IO (Except Transport.Failure (Option ByteArray)) := do
  let task ← Async.toIO stream.recv?
  for _ in [:200] do
    if ← IO.hasFinished task then return ← Async.block (Async.ofAsyncTask task)
    IO.sleep 5
  stream.abort
  throw (IO.userError "TLS read blocked after shutdown")

def tlsSessions (writerLimits : Http2.WriterLimits := {}) :
    IO (Http2.Client.TlsBootstrap × Http2.Tls.ServerSession × ByteArray) := do
  let (address, accepted) ← acceptTls (← tlsServerConfig ["http/1.1"]) (writerLimits := writerLimits)
  let bootstrap ← Http2.Client.bootstrapTls { address } {
    serverName := some "localhost"
    alpnProtocols := #["http/1.1"]
    trustAnchorsPEM := some testCertificatePem
  }
  pure (bootstrap, ← Async.block (Async.ofAsyncTask accepted))

def tlsPair : IO (Transport.ByteStream × Transport.ByteStream) := do
  let (bootstrap, session, leftover) ← tlsSessions
  let client ← Transport.Tls.ofClientSession bootstrap.session bootstrap.initialInbound
  let server ← Transport.Tls.ofServerSession session leftover
  pure (client, server)

/- Hold the production record writer at its socket submission point. The
handshake, ACKs, encryption, and retirement all use the real TLS session. -/
def withSocketWriter (session : Http2.Tls.ServerSession)
    (write : ByteArray → Async Unit) : IO Http2.Tls.ServerSession := do
  Async.block session.drainWriter
  let outbound ← Std.CloseableChannel.new
  let writer ← Http2.Tls.startWriterWith write outbound {}
  pure { session with outbound, writer }

/-- Keep one WebSocket write in flight until the connection owner starts
retirement. The peer must receive that exact frame followed by bad_record_mac. -/
def connectionFatalTlsTest : IO Unit := do
  let (bootstrap, session, leftover) ← tlsSessions
  let client := bootstrap.session
  let entered ← IO.Promise.new
  let retiring ← IO.Promise.new
  let server ← withSocketWriter session fun bytes => do
    entered.resolve ()
    discard <| Async.ofTask retiring.result?
    session.socket.send bytes
  let stream ← Transport.Tls.ofServerSession server leftover
  let .ok connection ← Connection.start .server { stream with
      retireImpl := fun _ => do
        retiring.resolve ()
        stream.retire }
    | throw (IO.userError "failed to start TLS server connection")
  try
    let pending ← Async.toIO (Connection.sendText connection "hi")
    discard <| IO.wait entered.result?
    expect ((← server.writerStats).items == 1) "WebSocket write was not in flight"
    let record ← IO.ofExcept (Tls.Client.sealApplication (← client.state.atomically get) "x".toUTF8)
    let wire := record.wireBytes
    Async.block (client.socket.send (wire.set! 5 (wire[5]! ^^^ 1)))
    let termination ← Async.block (Connection.wait connection)
    expect (termination.kind == .transportError) "fatal TLS error lost during teardown"
    expect (!(← Async.block (Async.ofAsyncTask pending)).isOk) "aborted send reported success"
    let deadline := some ((← IO.monoMsNow) + 2000)
    -- Limit the first read to the frame and its 22 bytes of TLS overhead
    -- so the fatal record cannot obscure plaintext coalesced before it.
    let frame ← Async.block (client.recvApp 26 (deadlineMs := deadline))
    expect (frame == some ⟨#[0x81, 2, 104, 105]⟩) "teardown dropped the in-flight frame"
    let alert ← try
        discard <| Async.block (client.recvApp (deadlineMs := deadline))
        pure "no fatal alert"
      catch error => pure (toString error)
    expect (alert.contains (toString (Tls.Client.Error.peerAlert 2 20)))
      s!"peer did not receive bad_record_mac: {alert}"
  finally
    retiring.resolve ()
    Connection.requestAbort connection
    discard <| Async.block (Connection.wait connection)
    Async.block bootstrap.close

/-- A fatal alert received during Upgrade must not elicit a second alert
or a close_notify from the server's retirement path. -/
def peerFatalTlsTest : IO Unit := do
  let (bootstrap, session, leftover) ← tlsSessions
  let server ← Transport.Tls.ofServerSession session leftover
  let client := bootstrap.session
  try
    let task ← Async.toIO (Server.handleHttp1 server (fun _ => pure (.accept {}))
      echoApplication (context := { scheme := "https" }))
    let fatal ← IO.ofExcept (Tls.Client.sealFatalAlert (← client.state.atomically get) 80)
    Async.block (client.socket.send fatal.wireBytes)
    let .error error ← Async.block (Async.ofAsyncTask task)
      | throw (IO.userError "server accepted an opening after a peer fatal alert")
    expect (error.kind == .transport && error.message.contains (toString (Tls.Server.Error.peerAlert 2 80)))
      s!"server lost peer fatal alert: {error.message}"
    expect (← Async.block (client.socket.recv? 16384)).isNone "server replied to a peer fatal alert"
  finally
    client.abort
    Async.block bootstrap.close

/-- Fail close_notify only after finishSend has returned success. The 403
itself reaches the client, but the server must report the failed drain. -/
def tlsRejectionDrainTest : IO Unit := do
  let (bootstrap, session, leftover) ← tlsSessions
  let retiring ← IO.Promise.new
  let reported ← IO.mkRef (none : Option Server.Error)
  let server ← withSocketWriter session fun bytes => do
    if (← session.state.atomically get).localClosed then
      discard <| Async.ofTask retiring.result?
      throw (IO.userError "failed writing close_notify")
    session.socket.send bytes
  let stream ← Transport.Tls.ofServerSession server leftover
  let client ← Transport.Tls.ofClientSession bootstrap.session
  try
    let task ← Async.toIO (Server.handleHttp1 { stream with
        retireImpl := fun _ => do
          retiring.resolve ()
          stream.retire }
      (fun _ => pure (.reject {})) echoApplication
      { onError := fun error => reported.set (some error) } { scheme := "https" })
    let .ok offer := Handshake.Http1.ClientOffer.create (← secureEndpointAt 443)
        "the sample nonce".toUTF8 | throw (IO.userError "invalid Upgrade fixture")
    let .error rejection ← Async.block (Transport.Http1.clientUpgrade client offer)
      | throw (IO.userError "expected rejection")
    expect (rejection.rejectionStatus? == some 403) "lost the HTTP rejection"
    let .error error ← Async.block (Async.ofAsyncTask task)
      | throw (IO.userError "server reported success after TLS writer failure")
    expect (error.kind == .transport && error.message.contains "failed writing close_notify" &&
      (← reported.get) == some error) s!"server did not report the writer failure: {error.message}"
  finally
    retiring.resolve ()
    client.abort
    Async.block client.retire

def pendingTlsTest : IO Unit := do
  let (bootstrap, session, _) ← tlsSessions
  let client ← Transport.Tls.ofClientSession bootstrap.session "pending client data".toUTF8
  let server ← Transport.Tls.ofServerSession session "pending server data".toUTF8
  try
    client.abort
    expect ((← recvTls client) matches .error { kind := .cancelled, .. })
      "abort leaked TLS handshake plaintext"
    Async.block server.retire
    expect ((← recvTls server) matches .error { kind := .cancelled, .. })
      "retirement leaked TLS handshake plaintext"
  finally
    Async.block client.retire

def tlsWriterFailureTest (closeNotify : Bool) : IO Unit := do
  let (bootstrap, session, leftover) ← tlsSessions { maxBytes := 1 }
  let server ← Transport.Tls.ofServerSession session leftover
  let expected := if closeNotify then "TLS record writer is closed"
    else "TLS application write exceeds writer byte bound"
  try
    -- close_notify now has a reserved slot outside the application budget.
    -- Close the queue to fail its admission. Test the byte limit separately.
    if closeNotify then Async.block session.drainWriter
    let failure? ← try
        if closeNotify then session.closeNotify else session.send "x".toUTF8
        pure none
      catch error => pure (some (toString error))
    expect (failure? == some expected && (← session.writerFailure?).map toString == failure? &&
        (← session.peerClosed))
      "failed to trigger local TLS writer failure"
    let .error error ← recvTls server | throw (IO.userError "writer failure became clean EOF")
    expect (error == Transport.Failure.closed "TLS record writer failed")
      s!"wrong local TLS failure: {error.message}"
    expect (!(← Async.block server.finishSend).isOk) "finishSend ignored writer failure"
    server.abort
    expect ((← recvTls server) matches .error { kind := .cancelled, .. })
      "writer failure masked local cancellation"
  finally
    let retiredError? ← try
        Async.block server.retire
        pure none
      catch error => pure (some (toString error))
    Async.block bootstrap.close
    expect (retiredError? == some expected) s!"retirement lost TLS writer failure: {retiredError?}"

def fatalTlsTest : IO Unit := do
  for truncated in [true, false] do
    let (bootstrap, session, leftover) ← tlsSessions
    let server ← Transport.Tls.ofServerSession session leftover
    try
      if truncated then
        Async.block bootstrap.session.socket.shutdown
      else
        -- A complete TLSCiphertext record too short to contain an AEAD tag.
        Async.block (bootstrap.session.socket.send ⟨#[23, 3, 3, 0, 1, 0]⟩)
      let .error error ← recvTls server | throw (IO.userError "fatal TLS read succeeded")
      expect (error.kind == (if truncated then .protocol else .io))
        s!"wrong fatal TLS read error: {error.message}"
      expect (!(← Async.block server.finishSend).isOk) "finishSend succeeded after fatal TLS read"
    finally
      Async.block server.retire
      bootstrap.session.abort
      Async.block bootstrap.close

def tlsShutdownTest (clientFirst : Bool) : IO Unit := do
  let (client, server) ← tlsPair
  let (sender, receiver) := if clientFirst then (client, server) else (server, client)
  try
    try
      expect (← Async.block (sender.send "final".toUTF8)).isOk "TLS write failed"
      expect (← Async.block sender.finishSend).isOk "TLS close_notify failed"
      expect (← Async.block sender.finishSend).isOk "TLS finishSend was not idempotent"
      let .ok (some bytes) ← recvTls receiver | throw (IO.userError "lost final TLS plaintext")
      expect (bytes == "final".toUTF8) "TLS shutdown changed the last plaintext"
      -- Both reads must complete without a TCP FIN, even if the close alert
      -- was coalesced with the final application record.
      for _ in [:2] do
        expect ((← recvTls receiver) matches .ok none) "close_notify did not yield EOF"
      expect (← Async.block (receiver.send "reply".toUTF8)).isOk "TLS half-close blocked a reply"
    finally
      -- Drop the opposite direction without sending a close_notify.
      receiver.abort
      Async.block receiver.retire
    let .ok (some reply) ← recvTls sender | throw (IO.userError "lost TLS reply")
    expect (reply == "reply".toUTF8) "truncation changed the TLS reply"
    let .error error ← recvTls sender | throw (IO.userError "bare TCP FIN became TLS EOF")
    expect (error.kind == .protocol && error.message.contains "close_notify")
      s!"unexpected TLS truncation error: {error.message}"
    expect ((← recvTls sender) matches .error _) "truncated TLS session later returned clean EOF"
    expect (!(← Async.block sender.finishSend).isOk) "cached finishSend success survived truncation"
  finally
    Async.block sender.retire

def missingWebSocketCloseTest : IO Unit := do
  for truncated in [false, true] do
    let (client, server) ← tlsPair
    let .ok connection ← Connection.start .client client
      | throw (IO.userError "failed to start TLS client")
    -- Neither peer sends a WebSocket Close frame. Only the TLS shutdown
    -- differs, and neither case is a clean WebSocket termination.
    if truncated then
      server.abort
      Async.block server.retire
    else
      try
        expect (← Async.block server.finishSend).isOk "server close_notify failed"
        expect ((← recvTls server) matches .ok none) "missing reciprocal close_notify on TLS EOF"
      finally
        Async.block server.retire
    let termination ← Async.block (Connection.wait connection)
    let expected := if truncated then Connection.TerminationKind.transportError else .endOfStream
    expect (termination.kind == expected && termination.peerClose?.isNone)
      "wrong WebSocket termination after TLS shutdown"
    let .error error ← Async.block (Connection.receive connection)
      | throw (IO.userError "missing WebSocket Close reported as a clean shutdown")
    expect (error.kind == .transport && error.message.contains "close_notify" == truncated)
      s!"wrong receive error after TLS shutdown: {error.message}"

def clientOpeningShutdownTest : IO Unit := do
  for rejected in [true, false] do
    let (address, accepted) ← acceptTls (← tlsServerConfig ["http/1.1"])
    let task ← Async.toIO do
      let (session, leftover) ← Async.ofAsyncTask accepted
      let server ← Transport.Tls.ofServerSession session leftover
      let .ok _ ← Transport.Http1.receiveUpgrade server
        | throw (IO.userError "missing client Upgrade request")
      if rejected then
        -- Keep the TLS send side open until the client reacts to the 403.
        let wire := "HTTP/1.1 403 Forbidden\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"
        expect (← server.send wire.toUTF8).isOk "failed to reject Upgrade"
      else
        expect (← server.finishSend).isOk "failed to close before Upgrade response"
      pure server
    let result ← Client.connect {
      endpoint := ← secureEndpointAt (portOf address)
      versionPolicy := .http1Only
      security := { trust := .pem testCertificatePem }
    }
    let server ← Async.block (Async.ofAsyncTask task)
    try
      let .error error := result | throw (IO.userError "client accepted a missing Upgrade")
      expect (error.kind == .handshake && error.message.contains "403" == rejected)
        s!"wrong opening error: {error.message}"
      expect ((← recvTls server) matches .ok none) "client dropped TLS during Upgrade shutdown"
    finally
      Async.block server.retire

def serverOpeningShutdownTest : IO Unit := do
  for rejected in [true, false] do
    let (client, server) ← tlsPair
    try
      let task ← Async.toIO (Server.handleHttp1 server (fun _ => pure (.reject {})) echoApplication
        (context := { scheme := "https" }))
      if rejected then
        let .ok offer := Handshake.Http1.ClientOffer.create (← secureEndpointAt 443)
            "the sample nonce".toUTF8 | throw (IO.userError "invalid Upgrade fixture")
        let .error error ← Async.block (Transport.Http1.clientUpgrade client offer)
          | throw (IO.userError "server accepted a rejected Upgrade")
        expect (error.rejectionStatus? == some 403) s!"wrong Upgrade rejection: {error.message}"
      else
        expect (← Async.block client.finishSend).isOk "client close_notify failed"
      let result ← Async.block (Async.ofAsyncTask task)
      if rejected then
        expect result.isOk "server failed to retire after rejection"
      else
        expect (result matches .error { kind := .transport, .. }) "server accepted an empty Upgrade"
      expect ((← recvTls client) matches .ok none) "server dropped TLS during Upgrade shutdown"
    finally
      Async.block client.retire

def insecureIdentityTest (identity : Tls.Identity) : IO Unit := do
  let security : Client.Security := { trust := .insecureSkipVerification, identity := some identity }
  expect ((reprStr security).contains "<redacted>") "client identity was not redacted"
  expect (security != Client.Security.mk .insecureSkipVerification) "client identity ignored in equality"
  let result ← Client.connect { endpoint := ← secureEndpointAt 1, security }
  expect (result matches .error { kind := .invalidArgument, .. })
    "insecure client credentials passed preflight"

public def main : IO Unit := do
  http1Integration
  plainOpeningDeadlineTest
  http2Integration
  secureHttp1Integration .http1Only "localhost" (some "http/1.1")
  secureHttp1Integration .negotiate "127.0.0.1" none
  secureHttp1Integration .http1Only "[::1]" none
  http1TlsHandoffTest
  pendingTlsTest
  tlsWriterFailureTest (closeNotify := true)
  tlsWriterFailureTest (closeNotify := false)
  tlsRejectionDrainTest
  connectionFatalTlsTest
  peerFatalTlsTest
  fatalTlsTest
  tlsShutdownTest true
  tlsShutdownTest false
  missingWebSocketCloseTest
  clientOpeningShutdownTest
  serverOpeningShutdownTest
  let identity ← clientIdentity
  insecureIdentityTest identity
  tlsRejectionTest identity "127.0.0.1" testCertificatePem none
    (toString Tls.Client.Error.noApplicationProtocol) 120
  for host in ["127.0.0.1", "[::1]"] do
    tlsRejectionTest identity host dnsOnlyCertificatePem (some "h2")
      "server hostname verification failed" 42
  secureHttp1RetryTest identity
  secureHttp2Integration identity
  IO.println "public client/server integration tests passed"
