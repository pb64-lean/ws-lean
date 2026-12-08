import Ws.Utf8
import Ws.Frame
import Ws.Message

open Ws

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

-- The bytewise transition sequence is the independent full-state/error
-- oracle; it does not share the production prefix path or native classifier.
private def reference (state : Utf8.State) (bytes : ByteArray) : Except Error Utf8.State :=
  bytes.foldlM (init := state) Utf8.feedByte

private def sameResult [DecidableEq α] (left right : Except Error α) : Bool :=
  match left, right with
  | .ok a, .ok b => decide (a = b)
  | .error a, .error b => decide (a = b)
  | _, _ => false

private def checkState (state : Utf8.State) (bytes : ByteArray) : IO Unit := do
  let stateRoot ← IO.mkRef state
  let stateText ← IO.mkRef (reprStr state)
  let inputRoot ← IO.mkRef bytes
  let values ← IO.mkRef bytes.data.toList
  let expected ← IO.mkRef (reference state bytes)
  let actual := Utf8.feed (← stateRoot.get) (← inputRoot.get)
  check (sameResult actual (← expected.get)) "partial feed changed complete State or exact Error"
  check ((reprStr (← stateRoot.get)) == (← stateText.get) &&
      (← inputRoot.get).data.toList == (← values.get) && bytes.data.toList == (← values.get))
    "partial feed changed retained state/input roots"

private def asciiText (count : Nat) : String :=
  String.ofList (List.replicate count 'A')

private def checkProgress (bytes : ByteArray) (offset : USize) (expectedEnd : Nat) : IO Unit := do
  let root ← IO.mkRef bytes
  let values ← IO.mkRef bytes.data.toList
  let actual := Ws.Internal.Utf8.validatedPrefixEnd (← root.get) offset
  check (actual.toNat == expectedEnd) "different exact validated/ASCII progress end"
  check (actual == Ws.Internal.Utf8.validatedPrefixEndReference bytes offset)
    "native progress differs from total executable reference"
  check ((← root.get).data.toList == (← values.get) && bytes.data.toList == (← values.get))
    "progress predicate changed retained input aliases"

private def progressCases : IO Unit := do
  let ascii := ByteArray.mk ((Array.range 128).map UInt8.ofNat)
  for offset in [:ascii.size + 1] do
    checkProgress ascii offset.toUSize ascii.size
  checkProgress ascii (ascii.size + 1).toUSize ascii.size
  checkProgress ascii (USize.ofNat (USize.size - 1)) ascii.size
  -- For valid complete text, exact boundaries succeed to size. Interior UTF8
  -- offsets start with a high continuation byte and can certify no ASCII byte.
  for text in #["", "A", "ABéCD€EF🙂tail\x00"] do
    let bytes := text.toUTF8
    for offset in [:bytes.size + 1] do
      let valid := (bytes.extract offset bytes.size).validateUTF8
      checkProgress bytes offset.toUSize (if valid then bytes.size else offset)
    checkProgress bytes (bytes.size + 1).toUSize bytes.size
    checkProgress bytes (USize.ofNat (USize.size - 1)) bytes.size
  -- Strict core passes valid Unicode before later failure. Its advanced pos
  -- must NOT replace the ASCII boundary saved before its first high byte.
  let laterFailures : Array (ByteArray × Array Nat) := #[
    ("ABéCD".toUTF8 ++ ByteArray.mk #[255], #[2, 2, 2, 3, 6, 6, 6, 7]),
    ("ABéCD".toUTF8 ++ ByteArray.mk #[0xf0, 0x90], #[2, 2, 2, 3, 6, 6, 6, 7, 8])]
  for (bytes, ends) in laterFailures do
    check (ends.size == bytes.size + 1) "wrong progress literal table geometry"
    for offset in [:ends.size] do
      checkProgress bytes offset.toUSize ends[offset]!
    checkProgress bytes (bytes.size + 1).toUSize bytes.size
    checkProgress bytes (USize.ofNat (USize.size - 1)) bytes.size
  -- Every lane in two words, word/tail seams, and unaligned clamped starts.
  -- The suffixes fail after their first high byte, including valid Unicode
  -- followed by an error: all have the same independently known ASCII end.
  for count in #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 31, 32, 63, 64, 65] do
    for bad in #[ByteArray.mk #[255], ByteArray.mk #[0xf0, 0x90],
        "éCD".toUTF8 ++ ByteArray.mk #[255]] do
      for start in #[0, 1, 2, 3] do
        let bytes := ByteArray.mk (Array.replicate start (0x80 : UInt8)) ++
          (asciiText count).toUTF8 ++ bad
        checkProgress bytes start.toUSize (start + count)
        checkProgress bytes 0 (if start == 0 then count else 0)

private def partialCases : IO Unit := do
  let longTail := (asciiText 128 ++ "\x00é🙂").toUTF8
  for token in #["é", "€", "🙂"] do
    let encoded := token.toUTF8
    for cut in [1:encoded.size] do
      let state ← IO.ofExcept ((reference {} (encoded.extract 0 cut)).mapError (·.message))
      check (!state.complete && state.remaining <= 3) "fixture did not create pending scalar"
      let continuation := encoded.extract cut encoded.size
      -- Exhaustion at every prefix position, including exact completion.
      for stop in [:continuation.size + 1] do
        checkState state (continuation.extract 0 stop)
      for tail in #[ByteArray.empty, longTail, "é🙂\x00suffix".toUTF8,
          ByteArray.mk #[255], ByteArray.mk #[0xf0, 0x90],
          longTail ++ ByteArray.mk #[255], longTail ++ ByteArray.mk #[0xe2, 0x82]] do
        checkState state (continuation ++ tail)
      -- Check suffix lengths around the eight-byte fast-path threshold and
      -- the next word boundary against the original bytewise fold.
      for length in #[7, 8, 9, 15, 16, 17] do
        checkState state (continuation ++ (asciiText length).toUTF8)
        checkState state (continuation ++ (asciiText (length - 1)).toUTF8 ++
          ByteArray.mk #[255])
        checkState state (continuation ++ (asciiText (length - 2)).toUTF8 ++
          ByteArray.mk #[0xf0, 0x90])
      for bad in (#[(0 : UInt8), 0x7f, 0xc0, 0xff] : Array UInt8) do
        checkState state (ByteArray.mk #[bad] ++ longTail)
  -- Original special continuation bounds must run before native suffix checks.
  for bytes in #[ByteArray.mk #[0xe0], ByteArray.mk #[0xed], ByteArray.mk #[0xf4]] do
    let state ← IO.ofExcept ((reference {} bytes).mapError (·.message))
    for tail in #[ByteArray.mk #[0x80, 0x80], ByteArray.mk #[0xa0, 0x80],
        ByteArray.mk #[0x90, 0x80, 0x80]] do
      checkState state (tail ++ longTail)
  let permissive : Utf8.State := {
    remaining := 1, codepoint := 0, minimum := 0, nextMinimum := 0, nextMaximum := 255 }
  -- This public state accepts 0xff as its last continuation under old feedByte.
  -- Validating the whole ByteArray or imposing a fresh continuation test is wrong.
  check (sameResult (Utf8.feed permissive (ByteArray.mk #[255, 65])) (.ok {}))
    "public permissive-state literal anchor changed"
  check (sameResult (Utf8.feed permissive
      (ByteArray.mk #[255] ++ (asciiText 16).toUTF8)) (.ok {}))
    "permissive-state anchor at the minimum suffix length changed"
  let unusual : Array Utf8.State := #[permissive,
    { permissive with remaining := 2 }, { permissive with remaining := 3 },
    { permissive with codepoint := 2^128 }, { permissive with minimum := 2^128 },
    { permissive with nextMinimum := 255, nextMaximum := 0 },
    { permissive with remaining := 4 }, { permissive with remaining := 2^64 },
    { permissive with remaining := 2^128 }, { permissive with remaining := 0 }]
  for state in unusual do
    for bytes in #[ByteArray.empty, ByteArray.mk #[65, 255], ByteArray.mk #[255, 65],
        ByteArray.mk #[0x80, 0x80, 0x80, 0x80] ++ longTail, longTail] do
      checkState state bytes

private def take (result : Except Error α) : IO α :=
  IO.ofExcept (result.mapError (·.message))

private def encode (frame : Frame.Frame) (key : UInt32) : IO ByteArray :=
  take (Frame.encode .client (some key) frame)

private def sameFrameState (left right : Frame.Decoder) : Bool :=
  decide (left.role = right.role) && decide (left.limits = right.limits) &&
  left.allowRsv1 == right.allowRsv1 && left.validateTextPayload == right.validateTextPayload &&
  left.buffered == right.buffered && left.fragmentedMessage == right.fragmentedMessage &&
  decide (left.fragmentTextUtf8? = right.fragmentTextUtf8?) &&
  decide (left.partialTextUtf8? = right.partialTextUtf8?) &&
  left.partialTextBytes == right.partialTextBytes

private def fragmentedCases : IO Unit := do
  let start : Frame.Frame := { fin := false, opcode := .text, payload := ByteArray.mk #[0xf0] }
  let ping : Frame.Frame := { opcode := .ping, payload := "?".toUTF8 }
  let body := (asciiText 128 ++ "\x00é").toUTF8
  let finalFrame : Frame.Frame := {
    opcode := .continuation
    payload := ByteArray.mk #[0x9f, 0x99, 0x82] ++ body }
  let prefixWire := (← encode start 1) ++ (← encode ping 2)
  let finalWire ← encode finalFrame 3
  let initial := Frame.Decoder.new .server (validateTextPayload := true)
  let whole := initial.feedBatch (prefixWire ++ finalWire)
  check (whole.error?.isNone && whole.frames == #[start, ping, finalFrame] &&
      whole.decoder.buffered.isEmpty && !whole.decoder.fragmentedMessage)
    "fragment/control/full-suffix decoded output changed"
  -- A second socket split leaves two pending continuations before a long suffix.
  let cut := finalWire.size - finalFrame.payload.size + 1
  let head := initial.feedBatch (prefixWire ++ finalWire.extract 0 cut)
  let tail := head.decoder.feedBatch (finalWire.extract cut finalWire.size)
  check (head.error?.isNone && head.frames == #[start, ping] &&
      tail.error?.isNone && tail.frames == #[finalFrame] && sameFrameState tail.decoder whole.decoder)
    "fragment plus transport split changed complete state/frames"
  let (messageDecoder, firstEvents) ← take ((Message.Decoder.new .server).feed start)
  let (messageDecoder, controlEvents) ← take (messageDecoder.feed ping)
  let (messageDecoder, finalEvents) ← take (messageDecoder.feed finalFrame)
  let expected : Message.Event := .message { kind := .text, data := "🙂".toUTF8 ++ body }
  check (firstEvents.isEmpty && controlEvents == #[.ping ping.payload] &&
      finalEvents == #[expected] && messageDecoder.fragment?.isNone)
    "message fragment/control output changed"
  let good := initial.feedBatch prefixWire
  for (ending, message) in #[(ByteArray.mk #[255], "invalid UTF-8 leading byte"),
      (ByteArray.mk #[0xf0, 0x90], "truncated UTF-8 sequence")] do
    let bad : Frame.Frame := { finalFrame with payload := finalFrame.payload ++ ending }
    let badWire ← encode bad 3
    let result := initial.feedBatch (prefixWire ++ badWire)
    check (result.frames == #[start, ping] &&
        sameFrameState result.decoder { good.decoder with buffered := badWire })
      "later malformed suffix changed valid fragment/control prefix or retained state"
    match result.error? with
    | some error =>
      check (error.kind == .invalidPayload && error.message == message)
        "later malformed suffix changed exact frame error"
    | none => throw (IO.userError "later malformed suffix was accepted")

def main : IO Unit := do
  progressCases
  partialCases
  fragmentedCases
  IO.println "UTF-8 partial suffix: original states/errors, clamped progress and fragment/control anchors passed"
