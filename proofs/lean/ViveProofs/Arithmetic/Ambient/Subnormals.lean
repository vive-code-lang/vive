-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Exceptions
import ViveProofs.Arithmetic.Ambient.Threshold

/-!
# Replacing subnormal operands with signed zero

A host input control can treat subnormal operands as signed zero at
the arithmetic operation. Raw argument transport and the earlier
integer preflight still observe the original representation. Every
subnormal has integer part zero, so the cast's computed word agrees
after this operand substitution. Independent output control selects
flushing of tiny results after full precision rounding.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient Floating

structure Subnormals where
  zeroInput : Bool := false
  zeroOutput : Bool := false
  deriving DecidableEq, Repr

def zeroSubnormal (p : Precision) (x : Raw p) :=
  let v := unpack p x
  if v.exponent = 0 then zero p v.negative else x

def replaceInputs : Event → Event
  | .fromInt p k n => .fromInt p k n
  | .convert p q x => .convert p q (zeroSubnormal p x)
  | .binary p op x y => .binary p op (zeroSubnormal p x) (zeroSubnormal p y)
  | .compare p op x y => .compare p op (zeroSubnormal p x) (zeroSubnormal p y)
  | .fma p x y z => .fma p (zeroSubnormal p x) (zeroSubnormal p y) (zeroSubnormal p z)
  | .sqrt p x => .sqrt p (zeroSubnormal p x)
  | .rint p x => .rint p (zeroSubnormal p x)
  | .truncate p k x r => .truncate p k (zeroSubnormal p x) r

def adjust (ctl : Subnormals) (e : Event) := if ctl.zeroInput then replaceInputs e else e

theorem adjust_output (ctl : Subnormals) (e : Event) : (adjust ctl e).output = e.output := by
  unfold adjust
  split
  · cases e <;> rfl
  · rfl

theorem adjust_returns (ctl : Subnormals) (e : Event) : (adjust ctl e).returns v ↔ e.returns v := by
  unfold adjust
  split
  · cases e <;> rfl
  · rfl

theorem zeroSubnormal_zero (p : Precision) (s : Bool) : zeroSubnormal p (zero p s) = zero p s := by
  cases p <;> cases s <;> rfl

theorem zeroSubnormal_twice (p : Precision) (x : Raw p) : zeroSubnormal p (zeroSubnormal p x) = zeroSubnormal p x := by
  by_cases low : (unpack p x).exponent = 0
  · have h : zeroSubnormal p x = zero p (unpack p x).negative := if_pos low
    rw [h,zeroSubnormal_zero]
  · have h : zeroSubnormal p x = x := if_neg low
    rw [h,h]

private theorem small_part (p : Precision) (x : Raw p) (low : (unpack p x).exponent = 0) :
    integral (decode p x) = some 0 := by
  let v := unpack p x
  have frac := (unpack_valid p x).2
  change v.fraction < p.unit at frac
  change v.exponent = 0 at low
  have pos := bias_pos p
  have valid := unpack_valid p x
  have h : magnitude p v < limit p 0 false := by
    have n := Nat.mul_le_mul_right p.unit (show 1 ≤ p.bias.toNat by omega)
    simp [magnitude, limit, Precision.integerLimit, low]
    omega
  have count := (magnitude_iff valid 0 false).mp h
  have exact : whole (significand p v) (scale p v) = 0 := by simpa [endPoint] using count
  rw [Floating.decode_eq]
  change integral (value p v) = some 0
  simp [value,low,special_pos,integral,exact]

theorem zeroSubnormal_integral (p : Precision) (x : Raw p) :
    integral (decode p (zeroSubnormal p x)) = integral (decode p x) := by
  unfold zeroSubnormal
  dsimp only
  split
  · rw [small_part p x (by assumption), decode_zero]
    simp [integral,whole]
  · rfl

theorem zeroSubnormal_truncation (p : Precision) (k : IntKind) (x : Raw p) :
    truncate? p k (zeroSubnormal p x) = truncate? p k x := by
  simp only [truncate?,zeroSubnormal_integral]

end ViveProofs.Arithmetic.Ambient
