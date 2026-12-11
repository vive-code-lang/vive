-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Byte predicates and integer decoding shared by the lexer and the token reader. -/
namespace Vive.Surface

namespace Lexer

/-- At end of input, zero cannot extend an ASCII token. Decode UTF-8 only for
    comment columns and diagnostics, where source characters matter. -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUtf8Byte i h else 0

@[inline] def ascii (c : Char) := c.toNat.toUInt8
@[inline] def letter (b : UInt8) := (ascii 'A' ≤ b && b ≤ ascii 'Z') || (ascii 'a' ≤ b && b ≤ ascii 'z') || b == ascii '_'
@[inline] def digit (b : UInt8) := ascii '0' ≤ b && b ≤ ascii '9'
@[inline] def hexDigit (b : UInt8) := digit b || (ascii 'A' ≤ b && b ≤ ascii 'F') || (ascii 'a' ≤ b && b ≤ ascii 'f')

end Lexer

open Lexer (ascii digit hexDigit) in
/-- Numeric tokens are ASCII. Accumulate directly while checking separators. -/
def number.readDigits (raw : String) (hex : Bool) (i n : Nat) (needsDigit : Bool) : Option Nat :=
  if h : i < raw.utf8ByteSize then
    let c := raw.getUtf8Byte i h
    if c == ascii '_' && !needsDigit then number.readDigits raw hex (i+1) n true
    else if digit c then number.readDigits raw hex (i+1) (n*(if hex then 16 else 10) + (c-ascii '0').toNat) false
    else if hex && hexDigit c then number.readDigits raw hex (i+1) (n*16 + ((c ||| 32).toNat - 'a'.toNat + 10)) false
    else none
  else if needsDigit then none else some n

def number.value? (raw : String) :=
  let hex := raw.startsWith "0x"
  number.readDigits raw hex (if hex then 2 else 0) 0 true

end Vive.Surface
