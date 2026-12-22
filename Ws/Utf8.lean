module

import CommonUtils.Text.Utf8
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

-- Project the shared validator's state onto the public scalar and byte bounds.
private def beginSequence (byte : UInt8) : Except Error State := do
  let .ok next := CommonUtils.Text.Utf8.feedByte .init byte
    | throw (Error.invalidPayload "invalid UTF-8 leading byte")
  match next with
  | .init => pure {}
  | .need1 => pure {
      remaining := 1, codepoint := byte.toNat &&& 0x1f, minimum := 0x80
    }
  | .need2 | .afterE0 | .afterED => pure {
      remaining := 2, codepoint := byte.toNat &&& 0x0f, minimum := 0x800
      nextMinimum := if next == .afterE0 then 0xa0 else 0x80
      nextMaximum := if next == .afterED then 0x9f else 0xbf
    }
  | .need3 | .afterF0 | .afterF4 => pure {
      remaining := 3, codepoint := byte.toNat &&& 0x07, minimum := 0x10000
      nextMinimum := if next == .afterF0 then 0x90 else 0x80
      nextMaximum := if next == .afterF4 then 0x8f else 0xbf
    }

private def nextRemaining? (state : State) (byte : UInt8) : Option Nat := do
  let pending : CommonUtils.Text.Utf8.State ←
    match state.remaining, state.nextMinimum, state.nextMaximum with
    | 1, 0x80, 0xbf => pure .need1
    | 2, 0x80, 0xbf => pure .need2
    | 3, 0x80, 0xbf => pure .need3
    | 2, 0xa0, 0xbf => pure .afterE0
    | 2, 0x80, 0x9f => pure .afterED
    | 3, 0x90, 0xbf => pure .afterF0
    | 3, 0x80, 0x8f => pure .afterF4
    | _, lo, hi =>
      -- Callers can construct states with arbitrary bounds and counts.
      guard (lo <= byte.toNat && byte.toNat <= hi)
      return state.remaining - 1
  match CommonUtils.Text.Utf8.feedByte pending byte with
  | .ok .init => some 0
  | .ok .need1 => some 1
  | .ok .need2 => some 2
  | _ => none

def feedByte (state : State) (byte : UInt8) : Except Error State := do
  if state.complete then return ← beginSequence byte
  let some remaining := nextRemaining? state byte
    | throw (Error.invalidPayload "invalid UTF-8 continuation byte")
  let codepoint := (state.codepoint <<< 6) ||| (byte.toNat &&& 0x3f)
  if remaining == 0 then
    unless state.minimum <= codepoint && codepoint.isValidChar do
      throw (Error.invalidPayload "invalid UTF-8 scalar value")
    pure {}
  else
    pure { state with remaining, codepoint, nextMinimum := 0x80, nextMaximum := 0xbf }

/-- Finish up to three pending continuations before checking the suffix.
If validation fails, skip only the certified ASCII prefix. -/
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

/-- Attempt native suffix validation when at least eight bytes will remain. -/
@[noinline] private def feedCold (state : State) (bytes : ByteArray) : Except Error State :=
  if 0 < state.remaining && state.remaining <= 3 &&
      state.remaining + 8 <= bytes.size then
    feedRepaired 3 state bytes 0
  else bytes.foldlM (init := state) feedByte

def feed (state : State) (bytes : ByteArray) : Except Error State := do
  -- Empty input preserves even a caller-supplied noncanonical state.
  if bytes.isEmpty then return state
  -- Only partial or invalid chunks need bytewise state and error details.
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
