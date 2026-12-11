-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Encoding
import Vive.IEEE.IntegerSqrt

/-! Executable IEEE arithmetic. A finite input represents significand × 2^scale.
    Finite intermediates use unbounded integers. -/
namespace Vive.IEEE

private def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(Int.ofNat n) else Int.ofNat n

def Number.invalid : Number := .nan false true 0

/-- Exact addition before rounding to a destination precision. -/
def sum : Number → Number → Number
  | .nan .., _ | _, .nan .. => Number.invalid
  | .infinity s, .infinity t => if s == t then .infinity s else Number.invalid
  | .infinity s, _ | _, .infinity s => .infinity s
  | .finite s a e, .finite t b f =>
    let common := min e f
    let z := signed s (a * 2^(e-common).toNat) + signed t (b * 2^(f-common).toNat)
    let negative := if z == 0 then s && t else decide (z < 0)
    .finite negative z.natAbs common

/-- Exact multiplication before rounding to a destination precision. -/
def product : Number → Number → Number
  | .nan .., _ | _, .nan .. => Number.invalid
  | .infinity _, .finite _ 0 _ | .finite _ 0 _, .infinity _ => Number.invalid
  | .infinity s, .infinity t | .infinity s, .finite t .. | .finite s .., .infinity t =>
    .infinity (s != t)
  | .finite s a e, .finite t b f => .finite (s != t) (a*b) (e+f)

def add (p : Precision) (a b : Raw p) := finish p (sum (decode p a) (decode p b))
def sub (p : Precision) (a b : Raw p) := add p a (negate p b)
def mul (p : Precision) (a b : Raw p) := finish p (product (decode p a) (decode p b))

def div (p : Precision) (a b : Raw p) : Raw p :=
  match decode p a, decode p b with
  | .nan .., _ | _, .nan .. | .infinity _, .infinity _ | .finite _ 0 _, .finite _ 0 _ => quietNaN p
  | .infinity s, .finite t .. | .finite s .., .finite t 0 _ => infinity p (s != t)
  | .finite s .., .infinity t => zero p (s != t)
  | .finite s n e, .finite t d f => pack p (s != t) n d (e-f)

/-- There is one rounding after the exact product and exact addition. -/
def fma (p : Precision) (a b c : Raw p) :=
  finish p (sum (product (decode p a) (decode p b)) (decode p c))

/-- Scale the exact square to the output significand's grid before rounding.
    Every positive finite binary32/64 operand has a normal square root. -/
def sqrt (p : Precision) (a : Raw p) : Raw p :=
  match decode p a with
  | .finite sign 0 _ => zero p sign
  | .infinity false => infinity p false
  | .finite false n scale =>
    let exponent := (Int.ofNat n.log2 + scale) / 2
    let unitScale := exponent - p.fractionBits
    let radicand := n <<< (scale - 2 * unitScale).toNat
    pack p false (IntegerSqrt.nearest radicand) 1 unitScale
  | _ => quietNaN p

/-- Moves and bit interchange use Raw unchanged. Arithmetic admits any quiet
    NaN when the reference result is NaN. All other bit patterns must agree. -/
def agrees (p : Precision) (reference actual : Raw p) : Bool :=
  match decode p reference, decode p actual with
  | .nan .., .nan _ true _ => true
  | .nan .., _ => false
  | _, _ => reference == actual

def Binary.apply (op : Binary) (p : Precision) (a b : Raw p) : Raw p := match op with
  | .add => IEEE.add p a b | .sub => IEEE.sub p a b | .mul => IEEE.mul p a b | .div => IEEE.div p a b

end Vive.IEEE
