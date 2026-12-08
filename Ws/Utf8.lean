module

public import Ws.Basic
public import Ws.Internal.Utf8

public section

namespace Ws.Utf8

/-- Incremental RFC 3629 state. Bounds on the first continuation byte exclude
overlong forms, surrogates, and code points above U+10FFFF as early as possible. -/
structure State where
  remaining : Nat := 0
  codepoint : Nat := 0
  minimum : Nat := 0
  nextMinimum : Nat := 0x80
  nextMaximum : Nat := 0xbf
  deriving Inhabited, Repr, DecidableEq

def State.complete (state : State) : Bool := state.remaining == 0

private def beginSequence (byte : Nat) : Except Error State :=
  if byte <= 0x7f then
    pure {}
  else if 0xc2 <= byte && byte <= 0xdf then
    pure {
      remaining := 1, codepoint := byte &&& 0x1f, minimum := 0x80
    }
  else if byte == 0xe0 then
    pure {
      remaining := 2, codepoint := byte &&& 0x0f, minimum := 0x800,
      nextMinimum := 0xa0
    }
  else if (0xe1 <= byte && byte <= 0xec) || (0xee <= byte && byte <= 0xef) then
    pure {
      remaining := 2, codepoint := byte &&& 0x0f, minimum := 0x800
    }
  else if byte == 0xed then
    pure {
      remaining := 2, codepoint := byte &&& 0x0f, minimum := 0x800,
      nextMaximum := 0x9f
    }
  else if byte == 0xf0 then
    pure {
      remaining := 3, codepoint := byte &&& 0x07, minimum := 0x10000,
      nextMinimum := 0x90
    }
  else if 0xf1 <= byte && byte <= 0xf3 then
    pure {
      remaining := 3, codepoint := byte &&& 0x07, minimum := 0x10000
    }
  else if byte == 0xf4 then
    pure {
      remaining := 3, codepoint := byte &&& 0x07, minimum := 0x10000,
      nextMaximum := 0x8f
    }
  else
    throw (Error.invalidPayload "invalid UTF-8 leading byte")

def feedByte (state : State) (byte : UInt8) : Except Error State := do
  let value := byte.toNat
  if state.remaining == 0 then
    beginSequence value
  else
    unless state.nextMinimum <= value && value <= state.nextMaximum do
      throw (Error.invalidPayload "invalid UTF-8 continuation byte")
    let codepoint := (state.codepoint <<< 6) ||| (value &&& 0x3f)
    let remaining := state.remaining - 1
    if remaining == 0 then
      unless state.minimum <= codepoint && codepoint <= 0x10ffff &&
          !(0xd800 <= codepoint && codepoint <= 0xdfff) do
        throw (Error.invalidPayload "invalid UTF-8 scalar value")
      pure {}
    else
      pure {
        state with
        remaining, codepoint, nextMinimum := 0x80, nextMaximum := 0xbf
      }

/-- Consume at most three original continuation transitions, preserving their
exact errors. After canonical completion, strict suffix success returns canonical.
On failure skip only its validated ASCII prefix, then fold from that reported
boundary; on exhaustion or lack of fuel, fold from the current offset.
The sole caller starts offset 0 with remaining 1..3, so offsets stay in 0..3. -/
@[noinline] private def feedRepaired (fuel : Nat) (state : State)
    (bytes : @& ByteArray) (offset : Nat) : Except Error State :=
  if state.complete then
    let resumeOffset := (Ws.Internal.Utf8.validatedPrefixEnd bytes offset.toUSize).toNat
    if resumeOffset == bytes.size then .ok {}
    else bytes.foldlM (init := state) (start := resumeOffset) feedByte
  else
    match fuel with
    | 0 => bytes.foldlM (init := state) (start := offset) feedByte
    | fuel + 1 =>
      if h : offset < bytes.size then
        match feedByte state bytes[offset] with
        | .error error => .error error
        | .ok next => feedRepaired fuel next bytes (offset + 1)
      else bytes.foldlM (init := state) (start := offset) feedByte
termination_by fuel

/-- Keep partial-state repair off the complete-state fast path. State transfers
through original transitions; fallback resumes from the current byte with its
corresponding state, without replaying already consumed bytes. -/
@[noinline] private def feedCold (state : State) (bytes : ByteArray) : Except Error State :=
  if 0 < state.remaining && state.remaining <= 3 &&
      state.remaining + 8 <= bytes.size then
    feedRepaired 3 state bytes 0
  else bytes.foldlM (init := state) feedByte

def feed (state : State) (bytes : ByteArray) : Except Error State := do
  -- Empty input preserves every state field, including a caller-supplied
  -- complete state that has not been canonicalized by a nonempty feed.
  if bytes.isEmpty then return state
  -- Complete valid chunks need no incremental state allocation per byte.
  -- A partial chunk or invalid input still uses the original state machine,
  -- preserving continuation bounds, partial states and exact error details.
  if state.complete && Ws.Internal.Utf8.validate bytes then return {}
  feedCold state bytes

def finish (state : State) : Except Error Unit := do
  unless state.complete do
    throw (Error.invalidPayload "truncated UTF-8 sequence")

def validate (bytes : ByteArray) : Except Error Unit := do
  finish (← feed {} bytes)

def decode (bytes : ByteArray) : Except Error String := do
  validate bytes
  match String.fromUTF8? bytes with
  | some value => pure value
  | none => throw (Error.invalidPayload "invalid UTF-8")

end Ws.Utf8
