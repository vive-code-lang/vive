-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Exact

/-!
# VC-007 · Arithmetic and conversions on floating-point bits

The exact operations work on mathematical signed ratios and the
classifications infinity and invalid. The reference rounds the final
exact value into the destination format. The operator theorems cover
all input bit patterns. For a fused multiply-add the product feeds
the exact sum directly, with one final application of the rounding
rule. The observation theorems apply the quiet-NaN policy at that
result.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

private theorem xor_eq (s t : Bool) : (s != t) = (s ^^ t) := by
  cases s <;> cases t <;> rfl

private theorem of_flip (x : Number) :
    Exact.ofNumber (flip x) = (Exact.ofNumber x).negate := by
  cases x <;> rfl

theorem operand_negate (p : Precision) (a : Raw p) :
    operand p (Vive.IEEE.negate p a) = (operand p a).negate := by
  rw [operand_eq, decode_negate, of_flip, operand_eq]

private theorem of_sum (x y : Number) :
    Exact.ofNumber (Vive.IEEE.sum x y) = (Exact.ofNumber x).add (Exact.ofNumber y) := by
  cases x <;> cases y <;> first
    | rfl
    | simp only [Vive.IEEE.sum, Exact.ofNumber, Exact.add, Nat.mul_one, Nat.shiftLeft_eq] <;> try rfl
  case infinity.infinity s t => cases s <;> cases t <;> rfl

private theorem of_product (x y : Number) :
    Exact.ofNumber (Vive.IEEE.product x y) = (Exact.ofNumber x).mul (Exact.ofNumber y) := by
  cases x <;> cases y <;> first
    | rfl
    | simp only [Vive.IEEE.product, Exact.ofNumber, Exact.mul, xor_eq] <;> try rfl
  case finite.infinity s n e t => cases n <;> simp [xor_eq] <;> rfl
  case infinity.finite s t n e => cases n <;> simp [xor_eq] <;> rfl

private theorem finish_spec (p : Precision) (x : Number) :
    ResultBits p (Exact.ofNumber x) (Vive.IEEE.finish p x) := by
  cases x <;> first | exact pack_spec _ _ _ _ _ Nat.zero_lt_one | rfl

theorem convert_spec (src dst : Precision) (a : Raw src) :
    ResultBits dst (operand src a) (convert src dst a) := by
  rw [operand_eq]
  exact finish_spec ..

theorem ofWord_spec (p : Precision) (word : UInt64) :
    Rounded p false word.toNat 1 0 (ofWord p word) :=
  pack_spec p false word.toNat 1 0 Nat.zero_lt_one

private theorem add_spec (p : Precision) (a b : Raw p) :
    ResultBits p ((operand p a).add (operand p b)) (Vive.IEEE.add p a b) := by
  rw [operand_eq, operand_eq, ← of_sum]
  exact finish_spec ..

private theorem mul_spec (p : Precision) (a b : Raw p) :
    ResultBits p ((operand p a).mul (operand p b)) (Vive.IEEE.mul p a b) := by
  rw [operand_eq, operand_eq, ← of_product]
  exact finish_spec ..

/-- Fused multiply-add rounds the exact product-plus-sum once. -/
theorem fma_spec (p : Precision) (a b c : Raw p) :
    ResultBits p (((operand p a).mul (operand p b)).add (operand p c)) (fma p a b c) := by
  rw [operand_eq, operand_eq, operand_eq, ← of_product, ← of_sum]
  exact finish_spec ..

private theorem rounded_zero (p : Precision) (s : Bool) (e : Int) :
    Rounded p s 0 1 e (zero p s) :=
  pack_spec p s 0 1 e Nat.zero_lt_one

private theorem div_spec (p : Precision) (a b : Raw p) :
    ResultBits p ((operand p a).div (operand p b)) (Vive.IEEE.div p a b) := by
  rw [operand_eq, operand_eq]
  unfold Vive.IEEE.div
  cases decode p a <;> cases decode p b <;>
    simp only [Exact.ofNumber, Exact.div, xor_eq] <;> try rfl
  case finite.infinity s n e t => exact rounded_zero p (s ^^ t) 0
  case finite.finite s n e t d f =>
    cases n <;> cases d <;> simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.mul_one, Nat.one_mul,
      xor_eq] <;> first | rfl | exact pack_spec _ _ _ _ _ (Nat.zero_lt_succ _)

/-- Every binary result has the specified classification and rounding. -/
theorem binary_spec (op : Binary) (p : Precision) (a b : Raw p) :
    ResultBits p (Exact.binary op (operand p a) (operand p b)) (op.apply p a b) := by
  cases op with
  | add => exact add_spec ..
  | sub =>
    have h := add_spec p a (Vive.IEEE.negate p b)
    rw [operand_negate] at h
    exact h
  | mul => exact mul_spec ..
  | div => exact div_spec ..

theorem binary_iff (op : Binary) (p : Precision) (a b raw : Raw p) :
    op.apply p a b = raw ↔ ResultBits p (Exact.binary op (operand p a) (operand p b)) raw :=
  (binary_spec ..).iff (Exact.binary_valid (operand_valid ..) (operand_valid ..))

theorem fma_iff (p : Precision) (a b c raw : Raw p) :
    fma p a b c = raw ↔ ResultBits p (((operand p a).mul (operand p b)).add (operand p c)) raw :=
  (fma_spec ..).iff (Exact.add_valid (Exact.mul_valid (operand_valid ..) (operand_valid ..)) (operand_valid ..))

theorem convert_iff (src dst : Precision) (a : Raw src) (raw : Raw dst) :
    convert src dst a = raw ↔ ResultBits dst (operand src a) raw :=
  (convert_spec ..).iff (operand_valid ..)

/-- The specification's quiet-NaN choice at a binary operation. -/
theorem binary_agrees (op : Binary) (p : Precision) (a b raw : Raw p) :
    agrees p (op.apply p a b) raw ↔ Permitted p (Exact.binary op (operand p a) (operand p b)) raw :=
  (binary_spec ..).agreement (Exact.binary_valid (operand_valid ..) (operand_valid ..))

theorem fma_agrees (p : Precision) (a b c raw : Raw p) :
    agrees p (fma p a b c) raw ↔ Permitted p (((operand p a).mul (operand p b)).add (operand p c)) raw :=
  (fma_spec ..).agreement (Exact.add_valid (Exact.mul_valid (operand_valid ..) (operand_valid ..)) (operand_valid ..))

theorem convert_agrees (src dst : Precision) (a : Raw src) (raw : Raw dst) :
    agrees dst (convert src dst a) raw ↔ Permitted dst (operand src a) raw :=
  (convert_spec ..).agreement (operand_valid ..)

/-- Adding two zeros is negative exactly when both signs are negative. -/
theorem add_zeros (p : Precision) (s t : Bool) :
    Vive.IEEE.add p (zero p s) (zero p t) = zero p (s && t) := by
  apply (binary_iff .add ..).mpr
  simp [operand_eq, decode_zero, Exact.binary, Exact.ofNumber, Exact.add,
    Exact.coefficient, ResultBits, rounded_zero]

/-- Exact cancellation gives positive zero for every finite operand. -/
theorem sub_self (finite : (decode p a).isFinite) : sub p a a = zero p false := by
  apply (binary_iff .sub ..).mpr
  rw [operand_eq]
  cases h : decode p a <;> simp [h, Number.isFinite] at finite
  case finite s n e =>
    cases s <;> simp +arith [Exact.binary, Exact.ofNumber, Exact.negate, Exact.add,
      Exact.coefficient, ResultBits, rounded_zero]

end ViveProofs.Arithmetic.Floating
