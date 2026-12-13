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

inductive RadixPrefix where
  | hex | binary
  deriving DecidableEq

@[inline] def numericDigit (b : UInt8) : Option RadixPrefix → Bool
  | none => digit b
  | some .hex => hexDigit b
  | some .binary => ascii '0' ≤ b && b ≤ ascii '1'

def radix : Option RadixPrefix → Nat
  | none => 10
  | some .hex => 16
  | some .binary => 2

@[inline] def radixAt? (s : String) (pos : Nat) (first : UInt8) : Option RadixPrefix :=
  if first != ascii '0' then none else
    let second := byteAt s (pos+1)
    if second == ascii 'x' then some .hex else if second == ascii 'b' then some .binary else none

@[inline] def prefix? (s : String) (pos : Nat) (first : UInt8) : Option RadixPrefix :=
  let pre := radixAt? s pos first
  if pre.isSome && numericDigit (byteAt s (pos+2)) pre then pre else none

end Lexer

open Lexer (ascii numericDigit radix RadixPrefix) in
/-- Numeric tokens are ASCII. Accumulate directly while checking separators. -/
def number.readDigits (raw : String) (pre : Option RadixPrefix) (i n : Nat) (needsDigit : Bool) : Option Nat :=
  if h : i < raw.utf8ByteSize then
    let c := raw.getUtf8Byte i h
    if c == ascii '_' && !needsDigit then number.readDigits raw pre (i+1) n true
    else if numericDigit c pre then
      let d := if c ≤ ascii '9' then (c-ascii '0').toNat else (c ||| 32).toNat - 'a'.toNat + 10
      number.readDigits raw pre (i+1) (n * radix pre + d) false
    else none
  else if needsDigit then none else some n

@[inline] def number.prefix? (raw : String) : Option Lexer.RadixPrefix :=
  Lexer.radixAt? raw 0 (Lexer.byteAt raw 0)

def number.value? (raw : String) :=
  let pre := number.prefix? raw
  number.readDigits raw pre (if pre.isSome then 2 else 0) 0 true

/-- Render source numerals in decimal when forming a Core declaration. -/
def number.decimal (raw : String) :=
  if raw.front.isDigit && !raw.isNat then (number.value? raw).elim raw toString else raw

end Vive.Surface
