module

public import Init.Data.String.Basic

public section

namespace Ws.Internal.ByteArrayUtf8

/-- Append all UTF-8 bytes, including interior NUL, to an owned destination.
The native implementation may reuse an exclusive buffer with enough capacity;
otherwise it uses the same conversion and byte-array append as this reference. -/
@[extern "ws_byte_array_append_utf8", expose]
def appendUtf8 (out : ByteArray) (text : @& String) : ByteArray :=
  out ++ text.toUTF8

theorem appendUtf8_eq (out : ByteArray) (text : String) :
    appendUtf8 out text = out ++ text.toUTF8 := rfl

end Ws.Internal.ByteArrayUtf8
