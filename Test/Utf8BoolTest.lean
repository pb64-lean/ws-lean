import Ws.Internal.ByteArrayUtf8
import Ws.Internal.Utf8

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- The original predicate and independent accepted/rejected anchors check
actual extern execution. Byte-value snapshots also protect retained aliases. -/
private def checkCase (label : String) (bytes : ByteArray) (expected : Bool) : IO Unit := do
  let inputRoot ← IO.mkRef bytes
  let snapshot ← IO.mkRef bytes.data.toList
  let old := bytes.validateUTF8
  let actual := Ws.Internal.Utf8.validate (← inputRoot.get)
  check (old == expected && actual == old) (label ++ ": strict Bool mismatch")
  check ((← inputRoot.get).data.toList == (← snapshot.get) &&
      bytes.data.toList == (← snapshot.get)) (label ++ ": retained input changed")

private def asciiText (count : Nat) : String :=
  String.ofList (List.replicate count 'A')

private def appendCases : IO Unit := do
  let initial := ByteArray.mk #[0xff, 0]
  for text in #["", "ASCII", "\x00é🙂", asciiText 128] do
    let expected := initial ++ text.toUTF8
    for capacity in #[initial.size, expected.size, expected.size + 32] do
      let fresh := fun () => (ByteArray.emptyWithCapacity capacity).push 0xff |>.push 0
      check (Ws.Internal.ByteArrayUtf8.appendUtf8 (fresh ()) text == expected)
        "UTF-8 append changed the explicit bytes"
      let retained ← IO.mkRef (fresh ())
      let result := Ws.Internal.ByteArrayUtf8.appendUtf8 (← retained.get) text
      check (result == expected && (← retained.get) == initial)
        "UTF-8 append changed a retained destination"

def main : IO Unit := do
  appendCases
  -- The helper itself accepts empty; Utf8.feed separately bypasses it on empty.
  checkCase "empty" ByteArray.empty true
  for value in [:256] do
    checkCase "all single bytes" (ByteArray.mk #[value.toUInt8]) (decide (value < 128))
  let allAscii := String.ofList ((List.range 128).map Char.ofNat)
  checkCase "all ASCII including NUL and DEL" allAscii.toUTF8 true
  -- Every lane of two complete words, with no scalar tail to hide the byte.
  for position in [:16] do
    for badByte in (#[(0x80 : UInt8), 0xff] : Array UInt8) do
      let bytes := ByteArray.mk ((List.range 16).toArray.map fun index =>
        if index == position then badByte else (65 : UInt8))
      checkCase "isolated high byte in complete word" bytes false
  let nul := String.singleton (Char.ofNat 0)
  let invalid : Array ByteArray := #[
    ByteArray.mk #[0x80], ByteArray.mk #[0xff],
    ByteArray.mk #[0xc0, 0x80], ByteArray.mk #[0xc1, 0xbf],
    ByteArray.mk #[0xe0, 0x9f, 0xbf], ByteArray.mk #[0xed, 0xa0, 0x80],
    ByteArray.mk #[0xf0, 0x8f, 0xbf, 0xbf], ByteArray.mk #[0xf4, 0x90, 0x80, 0x80],
    ByteArray.mk #[0xf5, 0x80, 0x80, 0x80], ByteArray.mk #[0xe2, 0x28, 0xa1],
    ByteArray.mk #[0xc2], ByteArray.mk #[0xe2, 0x82], ByteArray.mk #[0xf0, 0x90, 0x80]]
  for count in #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 30, 31, 32, 33,
      62, 63, 64, 65, 191, 192, 193, 4095, 4096, 4097] do
    let leading := asciiText count
    checkCase "ASCII word and tail lengths" leading.toUTF8 true
    checkCase "NUL before ASCII tail" (leading ++ nul ++ "tail").toUTF8 true
    for token in #["é", "€", "🙂"] do
      checkCase "late valid Unicode" (leading ++ token).toUTF8 true
      checkCase "Unicode then ASCII suffix" (token ++ leading).toUTF8 true
      checkCase "NUL and Unicode inside explicit length"
        (leading ++ nul ++ token ++ nul ++ "tail").toUTF8 true
    for bad in invalid do
      checkCase "malformed or truncated after ASCII prefix" (leading.toUTF8 ++ bad) false
      checkCase "later ASCII/NUL cannot repair malformed suffix"
        (leading.toUTF8 ++ bad ++ ByteArray.mk #[65, 0]) false
      checkCase "malformed after a valid nonASCII scalar"
        ((leading ++ "é").toUTF8 ++ bad) false
  IO.println "UTF-8 Bool: append, original predicate, anchors, word seams and retained bytes passed"
