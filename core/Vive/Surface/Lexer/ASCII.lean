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

inductive RadixPrefix where
  | hex | binary
  deriving DecidableEq

@[inline] def radix : Option RadixPrefix → UInt8
  | none => 10
  | some .hex => 16
  | some .binary => 2

/-- Decode ASCII digits and fold hexadecimal letters to lower case. -/
@[inline] def digit? (base c : UInt8) : Option Nat :=
  let d := c - ascii '0'
  if d < min 10 base then some d.toNat else
  let letter := (c ||| 32) - ascii 'a'
  if base == 16 && letter < 6 then some (letter + 10).toNat else none

@[inline] def numericDigit (b : UInt8) (pre : Option RadixPrefix) : Bool :=
  (digit? (radix pre) b).isSome

@[inline] def digit (b : UInt8) := numericDigit b none

@[inline] def radixAt? (s : String) (pos : Nat) (first : UInt8) : Option RadixPrefix :=
  if first != ascii '0' then none else
    let second := byteAt s (pos+1)
    if second == ascii 'x' then some .hex else if second == ascii 'b' then some .binary else none

@[inline] def prefix? (s : String) (pos : Nat) (first : UInt8) : Option RadixPrefix :=
  let pre := radixAt? s pos first
  if pre.isSome && numericDigit (byteAt s (pos+2)) pre then pre else none

end Lexer

open Lexer (ascii radix RadixPrefix) in
/-- Accumulate digits in the selected radix while checking separators. -/
@[inline] def number.readDigits (raw : String) (pre : Option RadixPrefix) (i n : Nat) (needsDigit : Bool) :=
  go (radix pre) i n needsDigit
where
  go (base : UInt8) (i n : Nat) (need : Bool) : Option Nat :=
    if h : i < raw.utf8ByteSize then
      let c := raw.getUtf8Byte i h
      if c == ascii '_' && !need then go base (i+1) n true
      else match Lexer.digit? base c with
        | none => none
        | some d => go base (i+1) (n * base.toNat + d) false
    else if need then none else some n

@[inline] def number.prefix? (raw : String) : Option Lexer.RadixPrefix :=
  Lexer.radixAt? raw 0 (Lexer.byteAt raw 0)

def number.value? (raw : String) :=
  let pre := number.prefix? raw
  number.readDigits raw pre (if pre.isSome then 2 else 0) 0 true

/-- Render source numerals in decimal when forming a Core declaration. -/
def number.decimal (raw : String) :=
  if raw.front.isDigit && !raw.isNat then (number.value? raw).elim raw toString else raw

end Vive.Surface
