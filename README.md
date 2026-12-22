# ws-lean

`ws-lean` is a WebSocket protocol and networking library for Lean 4. It
implements RFC 6455 framing and opening handshakes, RFC 7692
`permessage-deflate`, and RFC 8441 WebSockets over HTTP/2.

The project is pre-release. Protocol behavior is implemented and tested, but
the high-level API may still change before the first stable release.

## Scope

The library provides:

- bounded, incremental HTTP/1.1 handshake, frame, message, and UTF-8 parsers;
- client masking with a fresh operating-system random key for every frame;
- fragmentation, interleaved control frames, automatic Pong replies, and the
  closing handshake;
- optional `permessage-deflate`, including context-takeover and window-size
  negotiation, raw DEFLATE framing, and decompression limits;
- plain TCP and TLS transports;
- HTTP/1.1 Upgrade and HTTP/2 Extended CONNECT adapters; and
- retained asynchronous ownership for readers, writers, cancellation, and
  transport retirement.

The pure framing and handshake modules can be used independently as a sans-I/O
protocol layer. The connection runtime owns an already-upgraded byte stream.
The client performs connection and opening-handshake setup; the server accepts
an already-connected plain or TLS byte stream, or supplies a composable HTTP/2
Extended CONNECT handler.

HTTP proxies, WebSocket multiplexing extensions, and HTTP/3 are not currently
part of the library.

## Client

`Client.connect` resolves the endpoint, opens TCP or TLS, performs the selected
HTTP mapping and WebSocket handshake, and returns a running `Connection`:

```lean
import Ws

open Std.Async
open Ws

def main : IO Unit := do
  let endpoint ← match Endpoint.parse "wss://example.com/chat" with
    | .ok endpoint => pure endpoint
    | .error error => throw (IO.userError error.message)
  let connected ← match ← Client.connect {
      endpoint
      compression? := some { clientMaxWindowBits := .any }
    } with
    | .ok connected => pure connected
    | .error error => throw (IO.userError error.message)
  match ← Async.block (Connection.sendText connected.connection "hello") with
  | .ok _ => pure ()
  | .error error => throw (IO.userError error.message)
  match ← Async.block (Connection.receive connected.connection) with
  | .ok (some (.message _)) => IO.println "received a message"
  | .ok (some _) => IO.println "received a control event"
  | .ok none => IO.println "the peer ended the connection"
  | .error error => throw (IO.userError error.message)
  match ← Async.block (Connection.close connected.connection) with
  | .ok _ => pure ()
  | .error error => throw (IO.userError error.message)
```

The default `.negotiate` version policy uses HTTP/1.1 or HTTP/2 according to
TLS ALPN and RFC 8441 capability. `.http1Only` and `.http2Only` are strict
alternatives. `connectAsyncWithCancellation` composes caller cancellation with
the finite opening timeout. A cancellation token can stop a send before
queue admission. Once admitted, the connection owns the write. Cancelling
the caller with `IO.cancel` stops observation without retracting that write.
Pending sends and receives wait for notifications without occupying a worker.
Cancellation tokens wake waiters directly. Lean 4.35 only sets a flag for
`IO.cancel`, so one shared timer checks those flags every 32 ms while calls
are pending. Senders also check before admission and receivers before taking
an event.

Retained async tasks can use `Connection.receiveCooperatively` with a
cancellation token. `tryReceiveCooperatively` polls the same result without
waiting. `sendTextCooperatively` waits for write completion, and
`sendTextBatchCooperatively` writes several text messages together while
preserving their WebSocket boundaries. Keep the sending task alive until it
completes. If a batch exceeds its frame or byte budget, or the connection
negotiated compression, the call returns `invalidArgument` before writing.
Callers can then retry with individual sends.

`wss` uses TLS 1.3 with system trust by default. Supply custom trust anchors
with `TrustPolicy.pem`. For mutual TLS, pass a validated `Tls.Identity` with
the `.clientAuth` purpose in `security := { identity := some identity }`.
Client credentials require server verification. The client rejects an identity
combined with `TrustPolicy.insecureSkipVerification`, which is intended only
for testing and diagnostics.

Compression is disabled unless the client supplies a `ClientOffer` and the
server selects it. Once negotiated, messages at least `compressionThreshold`
bytes are compressed by default; `Connection.SendOptions.compress?` overrides
that choice per message.

## Server

Server policy is shared by the two HTTP mappings. `handleHttp1` owns one
already-accepted plain or TLS stream. If the HTTP server has already parsed
the opening head, pass it to `Server.handleHttp1Request` along with the stream
positioned just after the head. Use `Transport.Http1.withInitialInbound` to
return any buffered frame bytes to that stream. `extendedConnectHandler`
produces a handler that can be installed in an HTTP/2 application table.

```lean
import Ws

open Std.Async
open Ws

def policy : Server.Policy := fun request => do
  if request.target == "/chat" then
    pure (.accept { compression := { enabled := true } })
  else
    pure (.reject { status := 404 })

def echo (session : Server.Session) : Async Unit := do
  let mut running := true
  while running do
    match ← Connection.receive session.connection with
    | .ok (some (.message message)) =>
        match ← Connection.send session.connection message with
        | .ok _ => pure ()
        | .error error => throw (IO.userError error.message)
    | .ok (some (.close _)) | .ok none => running := false
    | .ok (some _) => pure ()
    | .error error => throw (IO.userError error.message)

def serveHttp1 (stream : Transport.ByteStream) :
    Async (Except Server.Error Unit) :=
  Server.handleHttp1 stream policy echo

def websocketOverHttp2 :
    Except Server.Error Http2.ExtendedConnect.Handler :=
  Server.extendedConnectHandler policy echo
```

For an accepted TLS HTTP/1 connection, pass the session and any plaintext
left over from the handshake to `Transport.Tls.ofServerSession`. Call
`Server.handleHttp1` with `context := { scheme := "https" }`. TLS authentication
and listener ownership remain with the accepting server. Each handler owns
the accepted session until the application callback returns, then completes
or aborts shutdown and retires the transport. Opening policy has a finite
timeout, and HTTP/1 response writes have their own finite budget. If you
cancel the handler task returned by `Async.toIO` during policy evaluation,
the handler checks that request when the policy finishes or the deadline
expires. It then retires the HTTP/1 stream or rejects the HTTP/2 opening.
On an HTTP/1 timeout the handler aborts the stream and reports the error
immediately. A dedicated task oversees cleanup under `retirementTimeoutMs`,
so retirement can finish after the handler returns. A policy callback may
continue computing after timeout, but only the handler can send a response.

## Build and test

Bazel is authoritative:

```sh
bazel build --lockfile_mode=error //... //Conformance:echo_server //Conformance:load_client
bazel test //... --lockfile_mode=error
```

`MODULE.bazel` selects Lean 4.35.0 from `rules_lean`. Bazel and Lake pin
[`lean-common-utils` at `1127e34`](https://github.com/pb64-lean/lean-common-utils/tree/1127e3438dcabe2920224714008a75466d5ea123),
[`http2-lean` at `5350b5c`](https://github.com/pb64-lean/http2-lean/tree/5350b5c1be849925dad797f0bd4966588a3839ed),
and [`tls13-lean` at `025ec49`](https://github.com/pb64-lean/tls13-lean/tree/025ec49c68e3a6ef5f1745d3e3e52258b44a54c7).
With Elan and a C/C++ toolchain installed, Lake builds the Lean library and
both native UTF-8 tests.

```sh
lake build
lake exe utf8_bool_test
lake exe utf8_partial_test
```

The interoperability runner is manual because it requires Docker:

```sh
Conformance/run-autobahn-server.sh
```

It uses a pinned Autobahn Testsuite image, omits only the explicitly
limits/performance-oriented category 9, covers compression categories 12 and
13, and rejects non-strict, unclean, wrong-code, or otherwise failing reports.
See [Conformance/README.md](Conformance/README.md) for focused runs and report
retention.

## Security defaults

Secure clients verify the certificate chain and match the endpoint against a
DNS or IP subject alternative name. Only valid DNS names are sent in SNI.
IPv4 and IPv6 literals must match an IP address in the certificate. Endpoint
parsing accepts ASCII URIs and already-IDNA-encoded DNS names. It rejects
ambiguous numeric names, percent-encoded hosts, IPvFuture literals, IPv6 zone
identifiers, and IRIs.

For `wss`, `.http2Only` requires `h2` during the TLS handshake, before the
client sends a certificate or completes the handshake. If the server omits
ALPN, `.http1Only` and `.negotiate` use HTTP/1.1. If the server selects `h2`
but its SETTINGS omit Extended CONNECT support, `.negotiate` retries once on a
fresh TLS connection offering only HTTP/1.1.

The client draws every frame mask and HTTP/1 handshake nonce from the
operating system through `HaclStar.Random.bytes`. If the operating system
cannot supply the requested bytes, the client retires the stream.

Before sending an HTTP/1 Upgrade request, the TLS client finishes any partial
record under the opening deadline and rejects unsolicited application data
or peer closure. HTTP/2 peers may send SETTINGS immediately after Finished.

The HTTP/1 TLS transport reports TCP EOF without `close_notify` as a
truncation error. A clean WebSocket shutdown requires a WebSocket Close
handshake and successful transport shutdown, including the TLS writer drain.

Peer-controlled handshake, frame, message, fragment, and inflated-payload sizes
are bounded before application delivery. HTTP field injection, invalid masking,
reserved opcodes and bits, non-minimal lengths, invalid close codes, malformed
UTF-8, and unnegotiated compression are rejected with typed failures and the
applicable WebSocket close status.

Application delivery uses a bounded queue without blocking the protocol reader.
Exhausting that queue terminates the connection with Close 1008, preserving
bounded memory and control-frame liveness. Each Ping is answered before its
observable event is offered to the application. Frames are processed in wire
order; a valid peer Close is replied to exactly once, retained in the termination
result, offered to the application when capacity remains, and ends message
processing without inspecting coalesced data after it.

The pinned networking runtime cannot cancel an operating-system DNS request,
connect, or write that is already in flight. Cooperative opening cancellation
requests transport shutdown and gives cleanup a bounded grace period. If a
native operation has not settled, its retained continuation later retires the
socket and releases the per-address attempt lease. Connection shutdown likewise
bounds Lean task ownership and may leave an in-flight native promise or
descriptor to settle under the operating system and runtime finalizer.

`permessage-deflate` can expose secrets through compression side channels when
an application places attacker-controlled and confidential values in the same
compression context. Applications should disable compression or disable
context takeover for such traffic.

See [SECURITY.md](SECURITY.md) for vulnerability reporting and the precise
trusted-computing boundary.

## Standards

- [RFC 6455 — The WebSocket Protocol](https://www.rfc-editor.org/rfc/rfc6455)
- [RFC 7692 — Compression Extensions for WebSocket](https://www.rfc-editor.org/rfc/rfc7692)
- [RFC 8441 — Bootstrapping WebSockets with HTTP/2](https://www.rfc-editor.org/rfc/rfc8441)

## License

Apache License 2.0. See [LICENSE](LICENSE).
