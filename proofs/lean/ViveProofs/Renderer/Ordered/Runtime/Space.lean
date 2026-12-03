-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime.Model

/-! Mathematical displacement of a word. The room in the selected
    direction characterizes all representable points on that ray. -/
namespace ViveProofs.Renderer.Ordered.Runtime
open Vive.C.Scalar.Ordered
open Vive.C.Scalar.Ordered.Runtime (shift?)
variable {base d v : UInt64} {negative : Bool}

def signed (minus : Bool) (x : Nat) := if minus then -(x:Int) else (x:Int)
def move (base : UInt64) (negative : Bool) (n : Nat) := (base.toNat : Int) + signed negative n

theorem restore (d : Int) (fits : d.natAbs < 2^64) : signed (d < 0) d.natAbs.toUInt64.toNat = d := by
  rw [UInt64.toNat_ofNat_of_lt' fits,signed]
  cases d <;> simp <;> omega

theorem maximum : Forward.maximum.toNat + 1 = 2^64 := rfl

theorem available (neg : Bool) (lo : UInt64) :
    (Vive.C.Scalar.Ordered.Runtime.room neg lo).toNat = if neg then lo.toNat else Forward.maximum.toNat-lo.toNat := by
  cases neg
  · apply UInt64.toNat_sub_of_le
    apply UInt64.le_iff_toNat_le.mpr
    have := UInt64.toNat_lt lo
    have := maximum
    omega
  · rfl

theorem fits (neg : Bool) (lo : UInt64) (delta : Nat) :
    delta ≤ (Vive.C.Scalar.Ordered.Runtime.room neg lo).toNat ↔
      0 ≤ move lo neg delta ∧ move lo neg delta < (2^64 : Int) := by
  have := UInt64.toNat_lt lo
  have := maximum
  rw [available]
  cases neg <;> simp only [move,signed,Bool.false_eq_true,↓reduceIte] <;> omega

theorem move_exact : shift? base negative d = some v ↔ (v.toNat : Int) = move base negative d.toNat := by
  have vm := UInt64.toNat_lt v
  unfold shift?
  by_cases ok : d.toNat ≤ (Vive.C.Scalar.Ordered.Runtime.room negative base).toNat
  · have no : ¬Vive.C.Scalar.Ordered.Runtime.room negative base < d := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp only [if_neg no,Option.some.injEq,←UInt64.toNat_inj]
    have room := (fits negative base d.toNat).mp ok
    cases negative <;> simp only [move,signed,Bool.false_eq_true,↓reduceIte] at room ⊢
    · rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
  · have yes : Vive.C.Scalar.Ordered.Runtime.room negative base < d := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [if_pos yes,fits] at *
    constructor
    · intro e; cases e
    · intro e; omega

theorem unscaled (n rate cap : UInt64) :
    (rate == 0 || n ≤ cap/rate) = true ↔ n.toNat * rate.toNat ≤ cap.toNat := by
  by_cases z : rate = 0
  · simp [z]
  have nz : 0 < rate.toNat := by
    have : rate.toNat ≠ 0 := by intro h; exact z (UInt64.toNat_inj.mp h)
    omega
  simp [z,UInt64.le_iff_toNat_le,UInt64.toNat_div,Nat.le_div_iff_mul_le nz]

end ViveProofs.Renderer.Ordered.Runtime
