-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core.ByteLiterals

def hex (c : Char) : Option Nat := do
  if '0' ≤ c && c ≤ '9' then return c.toNat - '0'.toNat
  let c := c.toLower
  if 'a' ≤ c && c ≤ 'f' then return 10 + c.toNat - 'a'.toNat
  none

/-- Each of the short escapes supplies a single byte. -/
def shortEscape : Char → Option UInt8
  | '"' => some 34 | '\\' => some 92
  | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | '0' => some 0
  | _ => none

/-- Quoted text is UTF-8. A hex escape denotes one byte, including values
    that do not encode text. No terminator is included in the view. -/
def decode (token : String) : Result (Array UInt8) :=
  match token.toList with
  | '"' :: rest => read rest #[]
  | _ => throw "expected a quoted byte literal"
where
  read : List Char → Array UInt8 → Result (Array UInt8)
    | ['"'], bytes => pure bytes
    | '"' :: _, _ => throw "unexpected text after byte literal"
    | '\\' :: 'x' :: a :: b :: rest, bytes => do
      let some hi := hex a | throw "expected two hex digits after \\x"
      let some lo := hex b | throw "expected two hex digits after \\x"
      read rest (bytes.push (16 * hi + lo).toUInt8)
    | '\\' :: c :: rest, bytes => do
      let some b := shortEscape c | throw s!"unknown byte escape '\\{c}'"
      read rest (bytes.push b)
    | c :: rest, bytes =>
      let bytes := if c.toNat < 128 then bytes.push c.toNat.toUInt8
        else (String.singleton c).toUTF8.data.foldl Array.push bytes
      read rest bytes
    | [], _ => throw "unterminated byte literal"

end Vive.Core.ByteLiterals
