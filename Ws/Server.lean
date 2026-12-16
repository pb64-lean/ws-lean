module

public import Http2.Server
public import Ws.Connection
public import Ws.Http2.Handshake
public import Ws.Transport.Http1
public import Ws.Transport.Http2
import Ws.Internal.Async

public section

namespace Ws.Server

open Std.Async

inductive ErrorKind where
  | invalidArgument
  | handshake
  | policy
  | transport
  | timeout
  | runtime
  | application
  deriving Inhabited, Repr, BEq, DecidableEq

structure Error where
  kind : ErrorKind
  message : String
  deriving Inhabited, Repr, BEq, DecidableEq

/-- Transport-independent opening metadata presented to server policy. -/
structure Request where
  mapping : Transport.Version
  scheme : String
  authority : String
  target : String
  origin? : Option String
  subprotocols : Array Handshake.Subprotocol
  extensions : Array Handshake.Extension
  headers : Headers

/-- A policy-controlled successful opening. Compression is selected only when
the peer offered a compatible permessage-deflate alternative. -/
structure Acceptance where
  subprotocol? : Option Handshake.Subprotocol := none
  compression : PerMessageDeflate.ServerConfig := {}
  extraHeaders : Headers := #[]

/-- A final HTTP rejection. Statuses are restricted to 400--599. -/
structure Rejection where
  status : Nat := 403
  reason : String := ""
  advertiseVersion : Bool := false
  extraHeaders : Headers := #[]

inductive Decision where
  | accept (acceptance : Acceptance)
  | reject (rejection : Rejection)

abbrev Policy := Request → Async Decision

structure Session where
  connection : Connection.Connection
  request : Request
  subprotocol? : Option Handshake.Subprotocol
  compression? : Option PerMessageDeflate.Parameters

/-- The application owns the session for the duration of this callback. When
it returns, the handler completes or aborts the close handshake and retires the
transport before returning to its caller. -/
abbrev Application := Session → Async Unit

structure Config where
  connection : Connection.Config := {}
  openingTimeoutMs : Nat := 10000
  openingWriteTimeoutMs : Nat := 5000
  retirementTimeoutMs : Nat := 200
  onError : Error → IO Unit := fun _ => pure ()

structure Http1Context where
  /-- `http` for a plain accepted socket and `https` for an accepted TLS
  stream. The value is exposed to policy; the HTTP/1 request does not carry it. -/
  scheme : String := "http"

private def failure (kind : ErrorKind) (message : String) : Error := { kind, message }

private def ofWsError (error : Ws.Error) : Error :=
  failure (if error.kind == .invalidArgument then .invalidArgument else .handshake) error.message

private def ofUpgradeFailure (error : Transport.Http1.UpgradeFailure) : Error :=
  failure (if error.kind == .transport || error.kind == .unexpectedEof then .transport else .handshake)
    error.message

private def validateConfig (config : Config) : Except Error Unit := do
  if config.openingTimeoutMs == 0 || config.openingWriteTimeoutMs == 0 ||
      config.retirementTimeoutMs == 0 then
    throw (failure .invalidArgument "server opening and retirement timeouts must be positive")
  let runtime := config.connection
  if runtime.limits.maxHandshakeBytes == 0 || runtime.limits.maxStartLineBytes == 0 ||
      runtime.limits.maxHeaderCount == 0 || runtime.limits.maxHeaderNameBytes == 0 ||
      runtime.limits.maxHeaderValueBytes == 0 || runtime.limits.maxFramePayloadBytes == 0 ||
      runtime.limits.maxMessagePayloadBytes == 0 ||
      runtime.limits.maxFragmentsPerMessage == 0 then
    throw (failure .invalidArgument "server protocol limits must be positive")
  if runtime.fragmentSize == 0 || runtime.fragmentSize > runtime.limits.maxFramePayloadBytes then
    throw (failure .invalidArgument
      "server fragmentSize must be between 1 and maxFramePayloadBytes")
  if runtime.closeTimeoutMs == 0 || runtime.retireTimeoutMs == 0 then
    throw (failure .invalidArgument "server close and runtime-retirement timeouts must be positive")
  if runtime.incomingCapacity == 0 then
    throw (failure .invalidArgument "server incomingCapacity must be positive")

private inductive Timed (α : Type) where
  | completed (value : α)
  | expired

private def deadlineReached (deadlineMs : Nat) (checkCancellation := true) : BaseIO Bool := do
  pure ((← IO.monoMsNow) >= deadlineMs || (checkCancellation && (← IO.checkCanceled)))

private def startRace (deadlineMs : Nat) (action : Async α) : IO (Internal.DeadlineRace α) :=
  Internal.DeadlineRace.start deadlineMs <| EAsync.asTask (prio := .dedicated) do
    if (← IO.monoMsNow) >= deadlineMs then throw (IO.userError "opening deadline elapsed")
    action

private def finishRace (race : Internal.DeadlineRace α) (deadlineMs : Nat)
    (onExpiry : IO Unit) (checkCancellation := true) : IO (Timed α) := do
  race.timer.stop
  if (← IO.hasFinished race.task) && !(← deadlineReached deadlineMs checkCancellation) then
    return .completed (← IO.ofExcept race.task.get)
  -- Wake obstructed writers before cancelling their retained owner.
  onExpiry
  IO.cancel race.task
  return .expired

/-- The task returned by this bind is exactly the public handler task. It
checks its own cancellation flag after preparation, before any response.
It needs a dedicated thread only to commit or clean up, never while waiting
for the request, policy, or application. -/
private def withOpeningDeadline (deadlineMs : Nat) (prepare : Async α)
    (onExpiry : IO Unit) (commit : IO (Timed α) → Async β) : Async β := do
  let (ready, finish) ← match ← (startRace deadlineMs prepare).toBaseIO with
    | .error error => pure (Task.pure none, throw error)
    | .ok race => pure (race.ready, finishRace race deadlineMs onExpiry)
  let owner ← IO.bindTask ready (prio := .dedicated) fun _ => Async.toIO (commit finish)
  Async.ofAsyncTask owner

/-- Waiting in the dedicated opening owner preserves cancellation across writes. -/
private def boundedWrite (deadlineMs : Nat) (action : Async α)
    (onExpiry : IO Unit) : IO (Timed α) := do
  if ← deadlineReached deadlineMs then
    onExpiry
    return .expired
  let race ← startRace deadlineMs action
  discard <| IO.wait race.ready
  finishRace race deadlineMs onExpiry

/-- Always launch cleanup, even if its dedicated task starts late. The
retirement deadline bounds the wait independently of opener cancellation. -/
private def startRetirement (stream : Transport.ByteStream) (config : Config) :
    IO (Task (Option Unit) × IO (Timed Unit)) := do
  let deadlineMs := (← IO.monoMsNow) + config.retirementTimeoutMs
  let race ← Internal.DeadlineRace.start deadlineMs <|
    EAsync.asTask stream.retire (prio := .dedicated)
  return (race.ready, finishRace race deadlineMs stream.abort (checkCancellation := false))

private def retireStream (stream : Transport.ByteStream) (config : Config) :
    IO (Except Error Unit) := do
  try
    let (ready, finish) ← startRetirement stream config
    discard <| IO.wait ready
    match ← finish with
    | .completed () => pure (.ok ())
    | .expired => pure (.error (failure .timeout "timed out retiring the HTTP/1 WebSocket stream"))
  catch error =>
    stream.abort
    pure (.error (failure .transport (toString error)))

private def abortAndRetire (stream : Transport.ByteStream) (config : Config) : Async Unit := do
  stream.abort
  discard <| retireStream stream config

private structure Negotiated where
  parameters? : Option PerMessageDeflate.Parameters := none
  responseExtensions : Array Handshake.Extension := #[]

private def negotiate (request : Request) (acceptance : Acceptance) : Except Error Negotiated := do
  let selection? ← match PerMessageDeflate.selectServer acceptance.compression request.extensions with
    | .ok value => pure value
    | .error error => throw (ofWsError error)
  match selection? with
  | none => pure {}
  | some selection =>
      let extension ← match Handshake.parseExtensionItem selection.responseValue.toUTF8 with
        | .ok extension => pure extension
        | .error error => throw (ofWsError error)
      pure { parameters? := some selection.parameters, responseExtensions := #[extension] }

private def managedRejectionHeader (name : String) : Bool :=
  name == "connection" || name == "content-length" || name == "transfer-encoding" ||
    name == "upgrade" || name == "sec-websocket-version"

private def validateRejection (rejection : Rejection) : Except Error Unit := do
  unless 400 <= rejection.status && rejection.status <= 599 do
    throw (failure .invalidArgument "WebSocket rejection status must be between 400 and 599")
  for header in rejection.extraHeaders do
    let checked ← match Header.ofBytes header.name header.value with
      | .ok checked => pure checked
      | .error error => throw (ofWsError error)
    if managedRejectionHeader checked.name then
      throw (failure .invalidArgument s!"rejection field {checked.name} is managed by the server")

private def reasonPhrase (status : Nat) : String :=
  match status with
  | 400 => "Bad Request"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 426 => "Upgrade Required"
  | 429 => "Too Many Requests"
  | 500 => "Internal Server Error"
  | 503 => "Service Unavailable"
  | _ => "WebSocket Rejected"

private def buildHttp1Rejection (rejection : Rejection) : Except Error ByteArray := do
  validateRejection rejection
  let reasonBytes := rejection.reason.toUTF8
  unless reasonBytes.toList.all fun byte => byte == 0x09 || (0x20 <= byte && byte <= 0x7e) do
    throw (failure .invalidArgument "HTTP/1 rejection reason must contain ASCII field-value bytes")
  let reason := if rejection.reason.isEmpty then reasonPhrase rejection.status else rejection.reason
  let mut headers : Headers := #[]
  let connection := if rejection.status == 426 then "close, Upgrade" else "close"
  headers ← match headers.insert "Connection" connection with
    | .ok nextHeaders => pure nextHeaders
    | .error error => throw (ofWsError error)
  headers ← match headers.insert "Content-Length" "0" with
    | .ok nextHeaders => pure nextHeaders
    | .error error => throw (ofWsError error)
  if rejection.status == 426 then
    headers ← match headers.insert "Upgrade" "websocket" with
      | .ok nextHeaders => pure nextHeaders
      | .error error => throw (ofWsError error)
  if rejection.advertiseVersion then
    headers ← match headers.insert "Sec-WebSocket-Version" "13" with
      | .ok nextHeaders => pure nextHeaders
      | .error error => throw (ofWsError error)
  headers := headers.append rejection.extraHeaders
  let fields ← match Headers.serialize headers with
    | .ok fields => pure fields
    | .error error => throw (ofWsError error)
  pure <| s!"HTTP/1.1 {rejection.status} {reason}\r\n".toUTF8.append fields |>.append "\r\n".toUTF8

private def openingError (timeout : String := "timed out opening the HTTP/1 WebSocket connection") :
    BaseIO Error := do
  if ← IO.checkCanceled then return failure .runtime "WebSocket opening was cancelled"
  return failure .timeout timeout

/-- The dedicated opening owner has already aborted the stream. On timeout
a separate dedicated continuation retains retirement through its own deadline.
Even awaiting a completed task inside retirement can otherwise delay the
handler behind the policy that just timed out on the only worker. -/
private def expiredHttp1 (stream : Transport.ByteStream) (config : Config) :
    Async (Except Error Unit) := do
  let error ← openingError
  if error.kind == .timeout then
    let (ready, finish) ← startRetirement stream config
    IO.chainTask ready (prio := .dedicated) fun _ => do
      try discard <| finish
      catch _ => stream.abort
  else
    discard <| retireStream stream config
  return .error error

private def writeOpening (stream : Transport.ByteStream) (config : Config)
    (deadlineMs : Nat) (action : Async (Except Transport.Failure Unit)) :
    Async (Except Error Unit) := do
  let writeDeadline := min deadlineMs ((← IO.monoMsNow) + config.openingWriteTimeoutMs)
  let result ← try boundedWrite writeDeadline action stream.abort catch error =>
    abortAndRetire stream config
    return .error (failure .transport (toString error))
  match result with
  | .expired => expiredHttp1 stream config
  | .completed (.error error) =>
      abortAndRetire stream config
      pure (.error (failure .transport error.message))
  | .completed (.ok _) => pure (.ok ())

private def rejectHttp1 (stream : Transport.ByteStream) (config : Config)
    (deadlineMs : Nat) (rejection : Rejection) : Async (Except Error Unit) := do
  let wire ← match buildHttp1Rejection rejection with
    | .ok wire => pure wire
    | .error error =>
        abortAndRetire stream config
        return .error error
  if let .error error ← writeOpening stream config deadlineMs (stream.send wire) then
    return .error error
  if let .error error ← writeOpening stream config deadlineMs stream.finishSend then
    return .error error
  -- TLS finishSend enqueues close_notify. Retirement flushes it and can
  -- still report a late writer failure.
  retireStream stream config

private def validVersionToken (value : String) : Bool :=
  let bytes := value.toUTF8
  if bytes.isEmpty || bytes.size > 3 then false
  else if !bytes.toList.all fun byte => 0x30 <= byte && byte <= 0x39 then false
  else if bytes.size > 1 && bytes[0]! == 0x30 then false
  else bytes.size < 3 || bytes[0]! == 0x31 || bytes[0]! == 0x32

private def unsupportedVersionToken (value : String) : Bool :=
  validVersionToken value && value != "13"

private def requestHasUnsupportedVersion (headers : Headers) : Bool :=
  match Headers.getUnique? headers "sec-websocket-version" with
  | .ok (some value) =>
      match Header.asciiString? value with
      | some value => unsupportedVersionToken value
      | none => false
  | _ => false

private def closeSession (session : Session) : Async (Except Error Unit) := do
  let termination ← match ← Connection.close session.connection with
    | .ok termination => pure termination
    | .error error =>
        -- A queued Close can lose to transport teardown. Join the owner to
        -- recover the shutdown cause even if Close itself only saw .closed.
        Connection.requestAbort session.connection
        let kind := match error.kind with
          | .transport => ErrorKind.transport
          | .timeout => .timeout
          | _ => .runtime
        let termination ← try Connection.wait session.connection catch _ =>
          return .error (failure kind error.message)
        if termination.kind == .aborted || termination.kind == .clean then
          return .error (failure kind error.message)
        pure termination
  match termination.kind with
  | .clean => pure (.ok ())
  | .transportError | .endOfStream =>
      pure (.error (failure .transport (termination.detail?.getD "WebSocket transport failed")))
  | .timeout => pure (.error (failure .timeout (termination.detail?.getD "WebSocket close timed out")))
  | .aborted | .protocolError =>
      pure (.error (failure .runtime (termination.detail?.getD "WebSocket connection aborted")))

private def runApplication (stream : Transport.ByteStream) (config : Config)
    (request : Request) (acceptance : Acceptance) (negotiated : Negotiated)
    (application : Application) : Async (Except Error Unit) := do
  let started ← Connection.start .server stream config.connection negotiated.parameters?
  let connection ← match started with
    | .ok connection => pure connection
    | .error error =>
        abortAndRetire stream config
        return .error (failure .runtime error.message)
  let session : Session := {
    connection, request, subprotocol? := acceptance.subprotocol?,
    compression? := negotiated.parameters?
  }
  try
    application session
    closeSession session
  catch error =>
    Connection.requestAbort connection
    try discard <| Connection.wait connection catch _ => pure ()
    pure (.error (failure .application (toString error)))

private structure Http1Opening where
  request : Request
  acceptance : Acceptance
  negotiated : Negotiated

private inductive Http1RejectOutcome where
  | rejected
  | failed (error : Error)

private inductive Http1Plan where
  | reject (rejection : Rejection) (outcome : Http1RejectOutcome)
  | retire (error : Transport.Http1.UpgradeFailure)
  | accept (response : ByteArray) (opening : Http1Opening)

/-- An external parser supplies normalized fields. Bound their serialized size
here. The stream parser has already applied the limits to the original bytes. -/
private def parsedHeadFitsLimits (head : Handshake.Http1.Head) (limits : Limits) : Bool :=
  let startBytes := match head.startLine with
    | .request line => line.method.utf8ByteSize + 1 + line.target.utf8ByteSize +
        " HTTP/".utf8ByteSize + (toString line.version.major).utf8ByteSize + 1 +
        (toString line.version.minor).utf8ByteSize
    | .response _ => 0
  head.headers.size <= limits.maxHeaderCount && startBytes <= limits.maxStartLineBytes &&
    startBytes + 4 + Headers.serializedSize head.headers <= limits.maxHandshakeBytes &&
    head.headers.all (fun header => header.name.utf8ByteSize <= limits.maxHeaderNameBytes &&
      header.value.size <= limits.maxHeaderValueBytes)

/-- A suspended policy can outlive the opening. Keep only request metadata
in its continuation, including when the peer sent frames with the head. -/
private def prepareHttp1Head (raw : Handshake.Http1.Head)
    (policy : Policy) (context : Http1Context) : Async Http1Plan := do
  let accepted ← match Handshake.Http1.validateClientRequest raw with
    | .ok request => pure request
    | .error error =>
        let advertiseVersion := requestHasUnsupportedVersion raw.headers
        return .reject { status := 400, advertiseVersion } (.failed (ofWsError error))
  let request : Request := {
    mapping := .http1, scheme := context.scheme, authority := accepted.authority,
    target := accepted.target, origin? := accepted.origin?,
    subprotocols := accepted.subprotocols, extensions := accepted.extensions,
    headers := accepted.headers
  }
  let decision ← try policy request catch error =>
    return .reject { status := 500 } (.failed (failure .policy (toString error)))
  match decision with
  | .reject rejection =>
      match buildHttp1Rejection rejection with
      | .error error =>
          -- A policy cannot prevent a bounded final response by returning an
          -- invalid status, reason, or managed field.
          pure (.reject { status := 500 } (.failed error))
      | .ok _ =>
          pure (.reject rejection .rejected)
  | .accept acceptance =>
      let negotiated ← match negotiate request acceptance with
        | .ok negotiated => pure negotiated
        | .error error =>
            return .reject {
              status := if error.kind == .invalidArgument then 500 else 400 } (.failed error)
      let response ← match Handshake.Http1.buildServerResponse accepted {
          subprotocol? := acceptance.subprotocol?,
          extensions := negotiated.responseExtensions,
          extraHeaders := acceptance.extraHeaders } with
        | .ok response => pure response
        | .error error =>
            let mapped := ofWsError error
            return .reject {
              status := if mapped.kind == .invalidArgument then 500 else 400 } (.failed mapped)
      pure (.accept response { request, acceptance, negotiated })

private def prepareHttp1 (stream : Transport.ByteStream) (pending : IO.Ref (Option Transport.ByteStream))
    (policy : Policy) (limits : Limits) (context : Http1Context) : Async Http1Plan := do
  let (raw, upgraded) ← match ← Transport.Http1.receiveRequestHead stream limits with
    | .ok value => pure value
    | .error error =>
        if error.kind == .handshake then
          return .reject { status := 400 } (.failed (ofUpgradeFailure error))
        else
          return .retire error
  -- Hand coalesced bytes back to the owner. A late read cannot refill a
  -- slot already cleared on expiry.
  pending.modify (·.map fun _ => upgraded)
  prepareHttp1Head raw policy context

private def commitHttp1Plan (stream : Transport.ByteStream) (application : Application)
    (config : Config) (deadlineMs : Nat) (plan : Http1Plan) :
    Async (Except Error Unit) := do
  if ← deadlineReached deadlineMs then
    stream.abort
    return ← expiredHttp1 stream config
  match plan with
  | .retire error =>
      -- An authenticated EOF needs a reciprocal close_notify. For a failed
      -- read, abort stops ordinary sends while preserving a queued TLS alert
      -- for the same bounded retirement.
      if error.kind != .unexpectedEof then stream.abort
      match ← retireStream stream config with
      | .error shutdown => pure (.error shutdown)
      | .ok _ => pure (.error (ofUpgradeFailure error))
  | .reject rejection outcome =>
      match ← rejectHttp1 stream config deadlineMs rejection with
      | .error error => pure (.error error)
      | .ok _ =>
          match outcome with
          | .rejected => pure (.ok ())
          | .failed original => pure (.error original)
  | .accept response opening =>
      if let .error error ← writeOpening stream config deadlineMs (stream.send response) then
        return .error error
      runApplication stream config opening.request opening.acceptance
        opening.negotiated application

private def reportError (config : Config) (error : Error) : Async Unit :=
  try config.onError error catch _ => pure ()

private def handleHttp1Owned (stream : Transport.ByteStream) (policy : Policy)
    (application : Application) (config : Config) (context : Http1Context)
    (head : Option Handshake.Http1.Head := none) : Async (Except Error Unit) := do
  let validation := do
    validateConfig config
    unless context.scheme == "http" || context.scheme == "https" do
      throw (failure .invalidArgument "HTTP/1 server scheme must be http or https")
  if let .error error := validation then
    let task ← EAsync.asTask (prio := .dedicated) do
      abortAndRetire stream config
      reportError config error
      return .error error
    return ← Async.ofAsyncTask task
  let deadlineMs := (← IO.monoMsNow) + config.openingTimeoutMs
  -- A read can settle after its owner has already timed out and retired.
  let policy : Policy := fun request => do
    if ← deadlineReached deadlineMs then throw (IO.userError "opening policy deadline elapsed")
    policy request
  let pending ← IO.mkRef (some stream)
  let prepare := match head with
    | none => prepareHttp1 stream pending policy config.connection.limits context
    | some head =>
        if parsedHeadFitsLimits head config.connection.limits then
          prepareHttp1Head head policy context
        else
          pure (.reject { status := 400 }
            (.failed (failure .handshake "HTTP opening metadata exceeds configured limits")))
  withOpeningDeadline deadlineMs prepare stream.abort fun ready => do
    let result ← try
      let timed ← ready
      let owned := (← pending.swap none).getD stream
      match timed with
      | .expired => expiredHttp1 owned config
      | .completed plan => commitHttp1Plan owned application config deadlineMs plan
    catch error =>
      abortAndRetire stream config
      pure (.error (failure .runtime (toString error)))
    if let .error error := result then reportError config error
    pure result

/-- Handle one already-accepted plain or TLS HTTP/1 byte stream. The callback
is lifetime-scoped. An opening timeout aborts the stream immediately and
transfers retirement to a bounded cleanup task before reporting the timeout. -/
def handleHttp1 (stream : Transport.ByteStream) (policy : Policy)
    (application : Application) (config : Config := {}) (context : Http1Context := {}) :
    Async (Except Error Unit) :=
  handleHttp1Owned stream policy application config context

/-- Take ownership after an HTTP server has parsed the opening head. The stream
must begin with the first byte following that head, including any buffered bytes. -/
def handleHttp1Request (stream : Transport.ByteStream) (head : Handshake.Http1.Head)
    (policy : Policy) (application : Application) (config : Config := {}) (context : Http1Context := {}) :
    Async (Except Error Unit) :=
  handleHttp1Owned stream policy application config context (some head)

private def rejectionMetadata (rejection : Rejection) : Except Error Http2.Headers := do
  validateRejection rejection
  let mut metadata := Http2.Headers.empty
  if rejection.status == 426 then
    throw (failure .invalidArgument "HTTP/2 WebSocket rejection must not use status 426")
  if rejection.advertiseVersion then metadata := metadata.insert "sec-websocket-version" "13"
  for header in rejection.extraHeaders do
    let checked ← match Header.ofBytes header.name header.value with
      | .ok checked => pure checked
      | .error error => throw (ofWsError error)
    let (value, valueOctets?) := Http2.Header.decodeWireString checked.value
    metadata := metadata.push { name := checked.name, value, valueOctets? }
  -- Apply the same HTTP/2 field rules as the successful response builder.
  match Http2.ExtendedConnect.encodeResponse { status := rejection.status, headers := metadata } with
  | .ok _ => pure metadata
  | .error error => throw (failure .invalidArgument error.message)

private def h2Rejection (rejection : Rejection) : Http2.ExtendedConnect.Decision :=
  match rejectionMetadata rejection with
  | .ok headers => .reject { status := rejection.status, headers }
  | .error _ => .reject { status := 500 }

private def h2InvalidVersion (request : Http2.ExtendedConnect.Request) : Bool :=
  let values := request.headers.getAll "sec-websocket-version"
  values.size == 1 && unsupportedVersionToken values[0]!

private structure Http2Plan where
  decision : Http2.ExtendedConnect.Decision
  report? : Option Error := none

/-- Construct an RFC 8441 handler for composition into an HTTP/2 server's
application table. Each accepted tunnel is lifetime-scoped to `application`;
no connection task is detached. -/
def extendedConnectHandler (policy : Policy) (application : Application)
    (config : Config := {}) : Except Error Http2.ExtendedConnect.Handler := do
  validateConfig config
  pure fun raw => do
    let accepted ← match Http2.Handshake.validateServerRequest raw
        config.connection.limits with
      | .ok request => pure request
      | .error _ =>
          return h2Rejection { status := 400, advertiseVersion := h2InvalidVersion raw }
    let request : Request := {
      mapping := .http2, scheme := accepted.scheme, authority := accepted.authority,
      target := accepted.target, origin? := accepted.origin?,
      subprotocols := accepted.subprotocols, extensions := accepted.extensions,
      headers := accepted.headers
    }
    let deadlineMs := (← IO.monoMsNow) + config.openingTimeoutMs
    -- This worker may outlive a non-cooperative policy after the deadline. It
    -- only computes a plan: the handler task exclusively commits the returned
    -- HTTP decision and error callback after winning the deadline race.
    let opening : Async Http2Plan := do
      let decision ← try policy request catch error =>
        return {
          decision := h2Rejection { status := 500 },
          report? := some (failure .policy (toString error))
        }
      match decision with
      | .reject rejection => pure { decision := h2Rejection rejection }
      | .accept acceptance =>
          let negotiated ← match negotiate request acceptance with
            | .ok negotiated => pure negotiated
            | .error error =>
                return {
                  decision := h2Rejection {
                    status := if error.kind == .invalidArgument then 500 else 400 },
                  report? := some error
                }
          let response ← match Http2.Handshake.buildServerResponse accepted {
              subprotocol? := acceptance.subprotocol?,
              extensions := negotiated.responseExtensions,
              extraHeaders := acceptance.extraHeaders } with
            | .ok response => pure response
            | .error error =>
                let mapped := ofWsError error
                return {
                  decision := h2Rejection {
                    status := if error.kind == .invalidArgument then 500 else 400 },
                  report? := some mapped
                }
          pure { decision := .accept {
              status := response.status,
              headers := response.headers,
              run := fun tunnel => do
                let stream ← Transport.Http2.ofTunnel tunnel
                match ← runApplication stream config request acceptance negotiated application with
                | .ok _ => pure ()
                | .error error => reportError config error
            } }
    withOpeningDeadline deadlineMs opening (pure ()) fun ready => do
      let timed ← try ready catch error =>
        reportError config (failure .runtime (toString error))
        return h2Rejection { status := 500 }
      match timed with
      | .completed plan =>
          if let some error := plan.report? then reportError config error
          pure plan.decision
      | .expired =>
          reportError config (← openingError "timed out deciding the HTTP/2 WebSocket opening")
          pure (h2Rejection { status := 503 })

end Ws.Server
