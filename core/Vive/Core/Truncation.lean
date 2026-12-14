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

/-- The binary64 comparison key drops the sign by shifting one bit left.
    Every key is even, so consecutive limits can still differ by one. -/
def cutoff (p : Precision) (n : Nat) (other := n) : UInt64 :=
  match p with
  | .binary32 => n.toUInt64
  | .binary64 => (if n == other+1 then n+other else 2*n).toUInt64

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
def key (x : A) := if p == .binary64 then s.bin .shl x (s.lit 1) else s.mag p x
def one := s.lit (cutoff p (p.integerLimit 0))

/-- A one-sided interval occupies a single contiguous run of raw
    encodings. An interval containing zero accepts either sign of
    every fraction below one. -/
def below (x : A) : Range → B
  | .span first _ => s.cmp .lt x (s.lit first.toUInt64)
  | .signed .. => s.cmp .lt (s.key p x) (s.one p)

def outside (x : A) (low : B) : Range → B
  | .span _ stop => s.either low (s.cmp .le (s.lit stop.toUInt64) x)
  | .signed pos neg =>
    let limit := s.select (s.cmp .lt x (s.lit (signWeight p).toUInt64))
      (s.lit (cutoff p pos neg)) (s.lit (cutoff p neg pos))
    s.andNot (s.cmp .le limit (s.key p x)) low

def refuses (x : A) (r : Range) := s.outside p x (s.below p x r) r

def absolute (m : A) : A :=
  let exponent := s.bin .shr m (s.lit p.fractionBits.toUInt64)
  let shift := s.bin .sub (s.lit (p.bias.toNat+63).toUInt64) exponent
  let fixed := s.bin .bor (s.bin .shl m (s.lit (63-p.fractionBits).toUInt64)) (s.lit 0x8000000000000000)
  s.bin .shr fixed shift

def signed (x n : A) : A :=
  let mask := s.bin .sub (s.lit 0) (s.bin .shr x (s.lit (p.width-1).toUInt64))
  s.bin .sub (s.bin .xor n mask) mask

def result (x : A) (low : B) (d : IntDomain) : A :=
  let n := s.absolute p (s.mag p x)
  let full := if 0 ≤ d.lo then n else if d.hi ≤ 0 then s.bin .sub (s.lit 0) n else s.signed p x n
  if d.lo ≤ 0 ∧ 0 ≤ d.hi then s.select low (s.lit 0) full else full

def value (x : A) (d : IntDomain) := s.result p x (s.below p x (range p d)) d

end Words

end Vive.Core.Truncation
