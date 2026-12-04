-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Span.Formula
import ViveProofs.Renderer.Ordered.Runtime.Space

/-! The C helper admits a signed affine first address when its
    intermediate arithmetic is representable and the resulting
    address lies in the unsigned word domain. -/
namespace ViveProofs.Renderer.Ordered.Span
open Vive.C.Scalar.Ordered
open Vive.C.Scalar.Ordered.Span
open Renderer.Ordered.Runtime (signed move)
variable {a : Arguments}

/-- The multiplication of a positive coefficient must fit before
    subtracting an offset. A negative coefficient takes a positive
    offset as its starting point. -/
def representable (a : Arguments) := if a.subtractBase then a.subtractOffset = false
  else a.base.toNat*a.scale.toNat < 2^64

def address (a : Arguments) :=
  signed a.subtractBase (a.base.toNat*a.scale.toNat) + signed a.subtractOffset a.offset.toNat

theorem small (base scale room : UInt64) : large base scale room = false ↔ base.toNat*scale.toNat ≤ room.toNat := by
  rw [←Runtime.unscaled]
  by_cases z : scale = 0 <;> simp [large,z,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]

private theorem product (fit : a.base.toNat*a.scale.toNat < 2^64) :
    (a.base*a.scale).toNat = a.base.toNat*a.scale.toNat := by simp [UInt64.toNat_mul,Nat.mod_eq_of_lt fit]

theorem source_exact (a : Arguments) (v : UInt64) :
    a.source = some v ↔ representable a ∧ (v.toNat : Int) = address a := by
  have upper := UInt64.toNat_lt a.offset
  have max_ := Runtime.maximum
  unfold Arguments.source representable address
  cases neg : a.subtractBase
  · by_cases ok : a.base.toNat*a.scale.toNat < 2^64
    · have accepted := (small a.base a.scale Forward.maximum).mpr (by omega)
      simp only [Bool.false_eq_true,↓reduceIte,accepted,ok,true_and,Runtime.move_exact,move,product ok]
      rfl
    · have bad : large a.base a.scale Forward.maximum := by
        cases h : large a.base a.scale Forward.maximum
        · have := (small ..).mp h; omega
        · rfl
      simp only [Bool.false_eq_true,↓reduceIte,bad,ok,false_and]
      simp
  · cases sign : a.subtractOffset
    · by_cases ok : a.base.toNat*a.scale.toNat ≤ a.offset.toNat
      · have accepted := (small ..).mpr ok
        have eq : (a.base*a.scale).toNat = a.base.toNat*a.scale.toNat := product (by omega)
        have fits : a.base*a.scale ≤ a.offset := UInt64.le_iff_toNat_le.mpr (eq ▸ ok)
        simp only [↓reduceIte,accepted,Bool.false_or,Bool.false_eq_true,Option.some.injEq,true_and,signed,←UInt64.toNat_inj]
        rw [UInt64.toNat_sub_of_le _ _ fits,eq]
        omega
      · have bad : large a.base a.scale a.offset := by
          cases h : large a.base a.scale a.offset
          · have := (small ..).mp h; omega
          · rfl
        simp only [↓reduceIte,bad,Bool.false_or,Bool.false_eq_true,true_and,signed]
        constructor
        · intro h; cases h
        · intro h; omega
    · simp

end ViveProofs.Renderer.Ordered.Span
