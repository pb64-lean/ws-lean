module

public import Init.Data.String.Basic

public section

namespace Ws.Internal.Utf8

/-- Strict UTF-8 validity for all explicit ByteArray bytes, including NUL.
The native implementation skips a certified ASCII prefix before delegating
non-ASCII validation to the pinned runtime's original strict validator. -/
@[extern "ws_byte_array_validate_utf8", expose]
def validate (bytes : @& ByteArray) : Bool :=
  bytes.validateUTF8

theorem validate_eq (bytes : ByteArray) :
    validate bytes = bytes.validateUTF8 := rfl

/-- Total progress contract for an exact suffix. Strict success returns size;
otherwise return the first non-ASCII byte after the clamped start, without
trusting any Unicode progress made by a failed strict validation. The model
backs off to the original offset if its size cannot be represented by USize. -/
@[expose]
def validatedPrefixEndReference (bytes : ByteArray) (offset : USize) : USize :=
  if bytes.size < USize.size then
    let start := min offset.toNat bytes.size
    if (bytes.extract start bytes.size).validateUTF8 then bytes.size.toUSize
    else
      let asciiLength := ((bytes.data.toList.drop start).takeWhile
        (fun byte => decide (byte.toNat < 128))).length
      (start + asciiLength).toUSize
  else offset

/-- Borrowed explicit bytes and unboxed USize in/out. The native implementation
saves only its certified ASCII progress before calling the pinned strict core. -/
@[extern "ws_byte_array_validated_utf8_prefix_end", expose]
def validatedPrefixEnd (bytes : @& ByteArray) (offset : USize) : USize :=
  validatedPrefixEndReference bytes offset

theorem validatedPrefixEnd_eq (bytes : ByteArray) (offset : USize) :
    validatedPrefixEnd bytes offset = validatedPrefixEndReference bytes offset := rfl

end Ws.Internal.Utf8
