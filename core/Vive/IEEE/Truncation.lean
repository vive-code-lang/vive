-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Encoding

namespace Vive.IEEE

/-- Encoding of the first positive power of two outside an integer range
    with this many magnitude bits. -/
def Precision.integerLimit (p : Precision) (bits : Nat) : Nat :=
  (p.bias.toNat + bits) * p.unit

/-- Unsigned truncation admits negative fractions whose integer part is zero. -/
def truncWord? (p : Precision) (bits : Raw p) : Option UInt64 := do
  let .finite negative m e := decode p bits | none
  let q := (m <<< e.toNat) >>> (-e).toNat
  guard ((!negative || q == 0) && q < UInt64.size)
  return q.toUInt64

def fitsInt32 (signed : Bool) (z : Int) : Bool :=
  if signed then -2147483648 ≤ z && z < 2147483648 else 0 ≤ z && z < 4294967296

/-- The numerical model rounds the admitted integer once, to nearest even. -/
def fromInt32? (p : Precision) (signed : Bool) (w : UInt64) : Option (Raw p) := do
  let z := w.toBitVec.toInt
  guard (fitsInt32 signed z)
  return pack p (z < 0) z.natAbs 1 0

def truncInt32? (p : Precision) (signed : Bool) (bits : Raw p) : Option UInt64 := do
  let .finite negative m e := decode p bits | none
  let q := (m <<< e.toNat) >>> (-e).toNat
  let z : Int := if negative then -(q : Int) else q
  guard (fitsInt32 signed z)
  return UInt64.ofBitVec (BitVec.ofInt 64 z)

end Vive.IEEE
