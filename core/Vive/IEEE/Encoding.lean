-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Bits

/-! Decode binary formats and round an exact scaled ratio to nearest, ties to even. -/
namespace Vive.IEEE

inductive Number where
  | finite (negative : Bool) (significand : Nat) (scale : Int)
  | infinity (negative : Bool)
  | nan (negative quiet : Bool) (fraction : Nat)
  deriving Repr

def Number.isNaN : Number → Bool
  | .nan .. => true
  | _ => false

def Number.isFinite : Number → Bool
  | .finite .. => true
  | _ => false

def decode (p : Precision) (raw : Raw p) : Number :=
  let n := raw.toNat
  -- The bits above the fraction contain both the exponent and the sign.
  let high := n / p.unit
  let negative := decide (p.special < high)
  let exponent := high % (p.special + 1)
  let fraction := n % p.unit
  if exponent == p.special then
    if fraction == 0 then .infinity negative
    else .nan negative (decide (p.unit/2 ≤ fraction)) fraction
  else if exponent == 0 then .finite negative fraction (1 - p.bias - p.fractionBits)
  else .finite negative (p.unit + fraction) (Int.ofNat exponent - p.bias - p.fractionBits)

/-- Exact floor(log2(n/d)) for positive integers. -/
def logRatio (n d : Nat) : Int :=
  if d == 1 then n.log2 else
  let k := Int.ofNat n.log2 - Int.ofNat d.log2
  if d <<< k.toNat ≤ n <<< (-k).toNat then k else k-1

/-- Round (n/d) × 2^shift to the nearest integer. A tie chooses an even result. -/
def nearestEven (n d : Nat) (shift : Int) : Nat :=
  let a := n <<< shift.toNat
  let b := d <<< (-shift).toNat
  let q := a/b
  let twice := 2*(a%b)
  if b < twice || (b == twice && q%2 == 1) then q+1 else q

/-- Include the leading bit of the rounded significand. One unit sets
    the normal exponent. Two units carry into the next exponent, even
    at overflow. On the bottom grid, smaller values stay subnormal. -/
@[inline] def Precision.rounded (p : Precision) (negative : Bool) (e : Int) (significand : Nat) :=
  p.fields negative (e + p.bias - 1).toNat significand

/-- Encode a magnitude n/d × 2^scale at the given sign. Rounding is
    nearest, ties to even. A subnormal uses the minimum normal grid. -/
def pack (p : Precision) (negative : Bool) (n d : Nat) (scale : Int) : Raw p :=
  if n == 0 then zero p negative else
  let e := max (1-p.bias) (logRatio n d + scale)
  if p.bias < e then infinity p negative else
  p.rounded negative e (nearestEven n d (scale - e + p.fractionBits))

/-- Round a finite value or encode its special classification. -/
def finish (p : Precision) : Number → Raw p
  | .nan .. => quietNaN p
  | .infinity s => infinity p s
  | .finite s n e => pack p s n 1 e

def convert (src dst : Precision) (a : Raw src) := finish dst (decode src a)
def ofInt (p : Precision) (n : Int) := pack p (decide (n < 0)) n.natAbs 1 0

def ofWord (p : Precision) (a : UInt64) := pack p false a.toNat 1 0

theorem ofInt_word (p : Precision) (a : UInt64) : ofInt p a.toNat = ofWord p a := by
  simp [ofInt,ofWord,show ¬(a.toNat:Int) < 0 by omega]

end Vive.IEEE
