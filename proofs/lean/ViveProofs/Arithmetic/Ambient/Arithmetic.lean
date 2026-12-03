-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Result

/-!
# Exact arithmetic and cancellation in the caller's mode

Adding finite operands first aligns their powers and coefficients.
Exact cancellation between opposite signs gives negative zero in
the downward mode and positive zero otherwise. Two equal-signed
zero operands keep that sign. A fused operation adds the exact
product to its third operand before the one final rounding.

The representation and permitted-result theorems describe each
operation at all four modes. Nearest specializes to the production
IEEE reference on every input, including infinities and NaNs.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

private def opposite : Exact → Exact → Bool
  | .rational s .., .rational t .. => s != t
  | _, _ => false

private def negativeIfZero : Exact → Exact
  | .rational _ 0 d t => .rational true 0 d t
  | x => x

/-- Downward rounding chooses the negative sign at exact cancellation. -/
def addition (mode : Mode) (x y : Exact) :=
  if mode = .downward ∧ opposite x y then negativeIfZero (x.add y) else x.add y

def exactBinary (mode : Mode) : Binary → Exact → Exact → Exact
  | .add => addition mode
  | .sub => fun x y => addition mode x y.negate
  | .mul => Exact.mul
  | .div => Exact.div

def exactFused (mode : Mode) (x y z : Exact) := addition mode (x.mul y) z

private theorem negativeIfZero_valid (h : x.valid) : (negativeIfZero x).valid := by
  unfold negativeIfZero
  split <;> exact h

theorem addition_valid (mode : Mode) (a : x.valid) (b : y.valid) : (addition mode x y).valid := by
  unfold addition
  split
  · exact negativeIfZero_valid (Exact.add_valid a b)
  · exact Exact.add_valid a b

theorem exactBinary_valid (mode : Mode) (op : Binary) (a : x.valid) (b : y.valid) :
    (exactBinary mode op x y).valid := by
  cases op with
  | add => exact addition_valid mode a b
  | sub => exact addition_valid mode a (Exact.negate_valid b)
  | mul => exact Exact.mul_valid a b
  | div => exact Exact.div_valid a

theorem exactFused_valid (mode : Mode) (a : x.valid) (b : y.valid) (c : z.valid) :
    (exactFused mode x y z).valid := addition_valid mode (Exact.mul_valid a b) c

theorem nearest_binary (op : Binary) (x y : Exact) : exactBinary .nearest op x y = Exact.binary op x y :=
  by cases op <;> rfl

theorem nearest_fused (x y z : Exact) : exactFused .nearest x y z = (x.mul y).add z := rfl

def integer (n : Int) : Exact := .rational (n < 0) n.natAbs 1 0
def fromInteger (p : Precision) (mode : Mode) (n : Int) := finish p mode (integer n)
def changePrecision (src dst : Precision) (mode : Mode) (x : Raw src) := finish dst mode (operand src x)
def binary (p : Precision) (mode : Mode) (op : Binary) (x y : Raw p) :=
  finish p mode (exactBinary mode op (operand p x) (operand p y))
def fused (p : Precision) (mode : Mode) (x y z : Raw p) :=
  finish p mode (exactFused mode (operand p x) (operand p y) (operand p z))

theorem fromInteger_iff (p : Precision) (mode : Mode) (n : Int) (raw : Raw p) :
    fromInteger p mode n = raw ↔ Rounds p (modeDirection mode (n < 0)) (n < 0) n.natAbs 1 0 raw :=
  signed_round_iff Nat.zero_lt_one

theorem changePrecision_iff (src dst : Precision) (mode : Mode) (x : Raw src) (raw : Raw dst) :
    changePrecision src dst mode x = raw ↔ Result dst mode (operand src x) raw :=
  finish_iff (operand_valid ..)

theorem binary_iff (p : Precision) (mode : Mode) (op : Binary) (x y raw : Raw p) :
    binary p mode op x y = raw ↔ Result p mode (exactBinary mode op (operand p x) (operand p y)) raw :=
  finish_iff (exactBinary_valid mode op (operand_valid ..) (operand_valid ..))

theorem fused_iff (p : Precision) (mode : Mode) (x y z raw : Raw p) :
    fused p mode x y z = raw ↔ Result p mode (exactFused mode (operand p x) (operand p y) (operand p z)) raw :=
  finish_iff (exactFused_valid mode (operand_valid ..) (operand_valid ..) (operand_valid ..))

theorem changePrecision_permits (src dst : Precision) (mode : Mode) (x : Raw src) (actual : Raw dst) :
    agrees dst (changePrecision src dst mode x) actual ↔ Accepts dst mode (operand src x) actual :=
  finish_accepts (operand_valid ..)

theorem binary_permits (p : Precision) (mode : Mode) (op : Binary) (x y actual : Raw p) :
    agrees p (binary p mode op x y) actual ↔ Accepts p mode (exactBinary mode op (operand p x) (operand p y)) actual :=
  finish_accepts (exactBinary_valid mode op (operand_valid ..) (operand_valid ..))

theorem fused_permits (p : Precision) (mode : Mode) (x y z actual : Raw p) :
    agrees p (fused p mode x y z) actual ↔ Accepts p mode (exactFused mode (operand p x) (operand p y) (operand p z)) actual :=
  finish_accepts (exactFused_valid mode (operand_valid ..) (operand_valid ..) (operand_valid ..))

theorem fromInteger_nearest (p : Precision) (x : UInt64) :
    fromInteger p .nearest x.toNat = ofWord p x := by
  simp [fromInteger, integer, finish, signed_nearest, ofWord, show ¬ (x.toNat : Int) < 0 by omega]

theorem changePrecision_nearest (src dst : Precision) (x : Raw src) :
    changePrecision src dst .nearest x = convert src dst x :=
  (finish_nearest (operand_valid ..)).mpr (convert_spec ..)

theorem binary_nearest (p : Precision) (op : Binary) (x y : Raw p) :
    binary p .nearest op x y = op.apply p x y := by
  rw [binary, nearest_binary]
  exact (finish_nearest (Exact.binary_valid (operand_valid ..) (operand_valid ..))).mpr (binary_spec ..)

theorem fused_nearest (p : Precision) (x y z : Raw p) : fused p .nearest x y z = fma p x y z :=
  (finish_nearest (exactFused_valid .nearest (operand_valid ..) (operand_valid ..) (operand_valid ..))).mpr (fma_spec ..)

theorem finish_zero (p : Precision) (mode : Mode) (s : Bool) (d : Nat) (t : Int) :
    finish p mode (.rational s 0 d t) = zero p s := rfl

theorem zero_sum (p : Precision) (mode : Mode) (s t : Bool) :
    binary p mode .add (zero p s) (zero p t) = zero p (if s = t then s else decide (mode = .downward)) := by
  by_cases negative : mode = .downward <;> cases s <;> cases t <;>
    simp [binary, exactBinary, addition, operand_eq, decode_zero, negative, opposite, negativeIfZero,
      Exact.ofNumber, Exact.add, Exact.coefficient, finish_zero]

theorem cancellation (finite : (decode p x).isFinite) (mode : Mode) :
    binary p mode .sub x x = zero p (decide (mode = .downward)) := by
  simp only [binary, operand_eq]
  cases eq : decode p x <;> simp [eq, Number.isFinite] at finite
  case finite s n t =>
    by_cases down : mode = .downward <;> cases s <;>
      simp +arith [exactBinary, addition, down, opposite, negativeIfZero, Exact.ofNumber, Exact.add,
        Exact.coefficient, Exact.negate, finish_zero]

end ViveProofs.Arithmetic.Ambient
