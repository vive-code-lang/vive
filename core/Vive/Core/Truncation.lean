-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer
import Vive.IEEE.Truncation

/-! Compute a checked truncation using only unsigned words. The renderer
    and both expression readers instantiate the same formula. -/
namespace Vive.Core.Truncation
open IEEE (Precision)

private abbrev signWeight (p : Precision) := 2 ^ (p.width-1)

def startLimit (d : IntDomain) (negative : Bool) : Nat :=
  (if negative then -d.hi else d.lo).toNat

def endLimit (d : IntDomain) (negative : Bool) : Nat :=
  ((if negative then -d.lo else d.hi)+1).toNat

inductive Range where
  | span (first stop : Nat)
  | signed (positive negative : Nat)

def range (p : Precision) (d : IntDomain) : Range :=
  let high := fun neg => p.integerCut (endLimit d neg)
  let low := fun neg => p.integerCut (startLimit d neg)
  if 0 < d.lo then .span (low false) (high false)
  else if d.hi < 0 then .span (signWeight p + low true) (signWeight p + high true)
  else .signed (high false) (high true)

/-- Build the numeric guard and result over an unsigned word algebra. -/
structure Words (Word Test : Type) where
  lit : UInt64 → Word
  bin : IR.Bin → Word → Word → Word
  cmp : IR.Cmp → Word → Word → Test
  either : Test → Test → Test
  andNot : Test → Test → Test
  select : Test → Word → Word → Word

namespace Words
variable (s : Words A B) (p : Precision)

def mag (x : A) := s.bin .band x (s.lit (signWeight p - 1).toUInt64)
def one := s.lit (p.integerLimit 0).toUInt64

/-- A one-sided interval occupies a single contiguous run of raw
    encodings. An interval containing zero accepts either sign of
    every fraction below one. -/
def below (x : A) : Range → B
  | .span first _ => s.cmp .lt x (s.lit first.toUInt64)
  | .signed .. => s.cmp .lt (s.mag p x) (s.one p)

def outside (x : A) (low : B) : Range → B
  | .span _ stop => s.either low (s.cmp .le (s.lit stop.toUInt64) x)
  | .signed pos neg =>
    let limit := s.select (s.cmp .lt x (s.lit (signWeight p).toUInt64)) (s.lit pos.toUInt64) (s.lit neg.toUInt64)
    s.andNot (s.cmp .le limit (s.mag p x)) low

def refuses (x : A) (r : Range) := s.outside p x (s.below p x r) r

def absolute (m : A) : A :=
  let exponent := s.bin .shr m (s.lit p.fractionBits.toUInt64)
  let shift := s.bin .sub (s.lit (p.bias.toNat+63).toUInt64) exponent
  let fixed := s.bin .bor (s.bin .shl m (s.lit (63-p.fractionBits).toUInt64)) (s.lit 0x8000000000000000)
  s.bin .shr fixed shift

def signed (x n : A) : A :=
  let sign := s.bin .shr x (s.lit (p.width-1).toUInt64)
  s.bin .add (s.bin .xor n (s.bin .sub (s.lit 0) sign)) sign

def result (x : A) (low : B) (d : IntDomain) : A :=
  let n := s.absolute p (s.mag p x)
  let full := if 0 ≤ d.lo then n else if d.hi ≤ 0 then s.bin .sub (s.lit 0) n else s.signed p x n
  if d.lo ≤ 0 ∧ 0 ≤ d.hi then s.select low (s.lit 0) full else full

def value (x : A) (d : IntDomain) := s.result p x (s.below p x (range p d)) d

end Words

end Vive.Core.Truncation
