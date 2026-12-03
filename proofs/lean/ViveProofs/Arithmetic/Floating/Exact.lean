-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Packing

/-!
# Exact floating-point arithmetic before rounding

An exact finite value has magnitude (n/d) × 2^scale and a separate
sign, so it can represent both zeros. Adding two finite values aligns
their powers and uses a common denominator. Multiplication and division
use products of exact integers. Division distinguishes a zero divisor
from a zero numerator. Infinity retains its sign, and invalid arithmetic
is classified separately. These rules operate before conversion to a
binary32 or binary64 encoding.

`ResultBits` gives the reference result. The language permits any
quiet NaN at an invalid result, using `Permitted`. The two predicates
agree at each numerical result, including both zeros and infinities.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

inductive Exact where
  | rational (negative : Bool) (num den : Nat) (power : Int)
  | infinity (negative : Bool)
  | invalid
  deriving DecidableEq, Repr

namespace Exact

def valid : Exact → Prop
  | .rational _ _ d _ => 0 < d
  | _ => True

/-- Arithmetic uses the classification of each NaN. Its incoming sign
    and payload remain accessible through the raw field operations. -/
def ofNumber : Number → Exact
  | .finite s n e => .rational s n 1 e
  | .infinity s => .infinity s
  | .nan .. => .invalid

def negate : Exact → Exact
  | .rational s n d e => .rational (!s) n d e
  | .infinity s => .infinity (!s)
  | .invalid => .invalid

def coefficient (s : Bool) (n : Nat) : Int := if s then -(Int.ofNat n) else Int.ofNat n

/-- Two negative zeros sum to negative zero. Cancellation of nonzero
    terms gives positive zero under the nearest-even rule. -/
def add : Exact → Exact → Exact
  | .rational s a b e, .rational t c d f =>
    let k := min e f
    let z := coefficient s (a * d * 2 ^ (e - k).toNat) + coefficient t (c * b * 2 ^ (f - k).toNat)
    .rational (if z == 0 then s && t else decide (z < 0)) z.natAbs (b * d) k
  | .infinity s, .infinity t => if s == t then .infinity s else .invalid
  | .infinity s, .rational .. | .rational .., .infinity s => .infinity s
  | _, _ => .invalid

def mul : Exact → Exact → Exact
  | .rational s a b e, .rational t c d f => .rational (s ^^ t) (a * c) (b * d) (e + f)
  | .infinity s, .infinity t => .infinity (s ^^ t)
  | .infinity s, .rational t n .. | .rational s n .., .infinity t =>
    if n = 0 then .invalid else .infinity (s ^^ t)
  | _, _ => .invalid

def div : Exact → Exact → Exact
  | .rational s a b e, .rational t c d f =>
    if c = 0 then (if a = 0 then .invalid else .infinity (s ^^ t))
    else .rational (s ^^ t) (a * d) (b * c) (e - f)
  | .infinity s, .rational t .. => .infinity (s ^^ t)
  | .rational s .., .infinity t => .rational (s ^^ t) 0 1 0
  | _, _ => .invalid

def binary : Binary → Exact → Exact → Exact
  | .add => add
  | .sub => fun a b => add a b.negate
  | .mul => mul
  | .div => div

theorem ofNumber_valid (x : Number) : (ofNumber x).valid := by cases x <;> simp [ofNumber, valid]

theorem negate_valid (h : valid a) : a.negate.valid := by cases a <;> exact h

theorem add_valid (x : valid a) (y : valid b) : (add a b).valid := by
  cases a <;> cases b <;> simp only [add] <;>
    first | exact True.intro | exact Nat.mul_pos x y | split <;> exact True.intro

theorem mul_valid (x : valid a) (y : valid b) : (mul a b).valid := by
  cases a <;> cases b <;> simp only [mul] <;>
    first | exact True.intro | exact Nat.mul_pos x y | split <;> exact True.intro

theorem div_valid (x : valid a) : (div a b).valid := by
  cases a <;> cases b <;> simp only [div] <;>
    first | exact True.intro | exact Nat.zero_lt_one | skip
  split
  · split <;> exact True.intro
  · exact Nat.mul_pos x (Nat.pos_of_ne_zero (by assumption))

theorem binary_valid (x : valid a) (y : valid b) : (binary op a b).valid := by
  cases op with
  | add => exact add_valid x y
  | sub => exact add_valid x (negate_valid y)
  | mul => exact mul_valid x y
  | div => exact div_valid x

end Exact

def operand (p : Precision) (raw : Raw p) : Exact := Exact.ofNumber (value p (unpack p raw))

theorem operand_valid (p : Precision) (raw : Raw p) : (operand p raw).valid :=
  Exact.ofNumber_valid _

theorem operand_eq (p : Precision) (raw : Raw p) : operand p raw = Exact.ofNumber (decode p raw) := by
  rw [decode_eq]
  rfl

/-- Rounding occurs once, at the final exact result. -/
def ResultBits (p : Precision) (num : Exact) (raw : Raw p) : Prop :=
  match num with
  | .rational s n d e => Rounded p s n d e raw
  | .infinity s => raw = encode p ⟨s, p.special, 0⟩
  | .invalid => raw = encode p ⟨false, p.special, p.unit / 2⟩

def Permitted (p : Precision) (num : Exact) (raw : Raw p) : Prop :=
  match num with
  | .invalid => Quiet p raw
  | _ => ResultBits p num raw

theorem ResultBits.unique (h : ResultBits p x a) (v : x.valid) (other : ResultBits p x b) : a = b := by
  cases x <;> first | exact Rounded.unique h v other | exact h.trans other.symm

theorem ResultBits.iff (h : ResultBits p x a) (v : x.valid) : a = b ↔ ResultBits p x b :=
  ⟨fun eq => eq ▸ h, h.unique v⟩

theorem ResultBits.invalid_iff (h : ResultBits p x a) : IsNaN p a ↔ x = .invalid := by
  cases x with
  | rational =>
    simp [Rounded.non_nan h]
  | infinity s =>
    change a = infinity p s at h
    simp [h, ← nan_iff, decode_infinity, Number.isNaN]
  | invalid =>
    change a = quietNaN p at h
    simp [h, ← nan_iff, decode_canonical, Number.isNaN]

theorem ResultBits.agreement (h : ResultBits p x reference) (v : x.valid) :
    agrees p reference actual ↔ Permitted p x actual := by
  rw [agrees_iff, Admits, h.invalid_iff, h.iff v]
  cases x <;> simp [Permitted]

end ViveProofs.Arithmetic.Floating
