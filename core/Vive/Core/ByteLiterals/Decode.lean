-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Core.ByteLiterals.Hex

namespace Vive.Core.ByteLiterals

/-- Each of the short escapes supplies a single byte. -/
def shortEscape : Char → Option UInt8
  | '"' => some 34 | '\\' => some 92
  | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | '0' => some 0
  | _ => none

/-- Scan the quoted UTF-8 string without allocating a character list.
    A hex escape supplies one byte, including non-text values. There is
    no terminator in the result. -/
def decode (token : String) : Result (Array UInt8) :=
  if token.front == '"' then read ⟨1⟩ #[]
  else throw "expected a quoted byte literal"
where
  read (pos : String.Pos) (bytes : Array UInt8) : Result (Array UInt8) :=
    if h : token.atEnd pos then throw "unterminated byte literal" else
    let c := token.get' pos h
    let next := token.next' pos h
    if c == '"' then
      if token.atEnd next then pure bytes else throw "unexpected text after byte literal"
    else if c == '\\' then
      if slash : token.atEnd next then throw "unterminated byte literal" else
      let escape := token.get' next slash
      let after := token.next' next slash
      if escape == 'x' then
        if h₁ : token.atEnd after then throw "unknown byte escape '\\x'" else
        let low := token.next' after h₁
        if h₂ : token.atEnd low then throw "unknown byte escape '\\x'" else
        match hex (token.get' after h₁), hex (token.get' low h₂) with
        | some hi, some lo => read (token.next' low h₂) (bytes.push (16 * hi + lo).toUInt8)
        | _, _ => throw "expected two hex digits after \\x"
      else
        match shortEscape escape with
        | some b => read after (bytes.push b)
        | none => throw s!"unknown byte escape '\\{escape}'"
    else
      let bytes := if c.toNat < 128 then bytes.push c.toNat.toUInt8
        else (String.utf8EncodeChar c).foldl Array.push bytes
      read next bytes
  termination_by token.utf8ByteSize - pos.byteIdx
  decreasing_by
    all_goals
      have live : pos.byteIdx < token.utf8ByteSize := by simpa [String.atEnd] using h
      apply Nat.sub_lt_sub_left live
      simp only [String.next'_eq]
      repeat first | exact token.lt_next _ | apply Nat.lt_trans _ (token.lt_next _)

end Vive.Core.ByteLiterals
