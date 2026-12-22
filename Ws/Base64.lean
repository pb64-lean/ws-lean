module

import CommonUtils.Codecs.Base64
public import Ws.Basic

public section

namespace Ws.Base64

def encode (bytes : ByteArray) : String :=
  CommonUtils.Codecs.Base64.encodeStd bytes

-- Only rejected inputs need the WebSocket distinctions between padding errors.
private def decodeError : List Char → Error
  | a :: b :: c :: d :: rest =>
      if !(digit a && digit b && (c == '=' || digit c) && (d == '=' || digit d)) then
        Error.invalidArgument "invalid Base64 character"
      else if c == '=' && d != '=' then
        Error.invalidArgument "invalid Base64 padding"
      else if d == '=' && !rest.isEmpty then
        Error.invalidArgument "Base64 padding appeared before the end"
      else decodeError rest
  | _ => Error.invalidArgument "Base64 encoding is not canonical"
where
  digit (c : Char) : Bool := c.isAlphanum || c == '+' || c == '/'

/-- Strict RFC 4648 Base64 with required padding and zero unused bits. -/
def decodeCanonical (value : String) : Except Error ByteArray := do
  if value.length % 4 != 0 then
    throw (Error.invalidArgument "Base64 length is not a multiple of four")
  match CommonUtils.Codecs.Base64.decodeStd? value with
  | some bytes => pure bytes
  | none => throw (decodeError value.toList)

end Ws.Base64
