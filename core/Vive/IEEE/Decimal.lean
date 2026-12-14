-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Encoding

/-! Decimal literals at their destination precision. -/
namespace Vive.IEEE

inductive DecimalPart where
  | whole | fraction | exponent | negativeExponent
  deriving DecidableEq

structure Decimal where
  digits : String := ""
  fraction : Nat := 0
  exponent : String := ""
  part : DecimalPart := .whole

def Decimal.value (digits : String) :=
  digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- Collect the digits of a lexed magnitude. Keep both runs as text so zero
    and extreme decimal orders can bypass large integer conversions. -/
def Decimal.step (s : Decimal) (c : Char) : Decimal :=
  if c.isDigit then
    match s.part with
    | .whole => { s with digits := s.digits.push c }
    | .fraction => { s with digits := s.digits.push c, fraction := s.fraction + 1 }
    | _ => { s with exponent := s.exponent.push c }
  else if c == '.' then { s with part := .fraction }
  else if c == 'e' || c == 'E' then { s with part := .exponent }
  else if c == '-' then { s with part := .negativeExponent }
  else s  -- A digit separator or a positive exponent sign.

def Decimal.shift (s : Decimal) : Int :=
  let n := Int.ofNat (value s.exponent)
  (if s.part == .negativeExponent then -n else n) - s.fraction

/-- Round directly at the requested precision. Beyond these decimal orders
    even the half-subnormal and overflow rounding boundaries have been crossed. -/
def ofDecimal (p : Precision) (spelling : String) : Raw p := Id.run do
  let parts := spelling.foldl Decimal.step {}
  let significant := parts.digits.dropWhile (· == '0')
  if significant.isEmpty then return zero p false
  let shift := parts.shift
  let order := shift + Int.ofNat significant.length - 1
  if order < (if p == .binary32 then -46 else -324) then return zero p false
  if order > (if p == .binary32 then 38 else 308) then return infinity p false
  return pack p false (Decimal.value significant * 10^shift.toNat) (10^(-shift).toNat) 0

end Vive.IEEE
