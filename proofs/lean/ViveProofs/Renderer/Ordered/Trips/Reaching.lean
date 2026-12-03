-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Trips.Crossing

/-! For inequality, the endpoint must be exactly reachable. The
    unsigned remainder and quotient recover precisely the positive
    mathematical solution of the stride equation. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.Core.Loops.Counting
variable {p : CountParams} {start first limit k : UInt64}

private theorem exactSteps {a b s : Int} {n : Nat} (neq : a ≠ b) (nz : s ≠ 0) :
    firstFalse? .different a b s = some n ↔ 0 < n ∧ b-a = (n:Int)*s := by
  simp only [firstFalse?,active,if_neg (not_not_intro neq),Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · split
    · rename_i tests
      intro got
      have eq := Option.some.inj got
      have signed : (n:Int) = (b-a)/s := by omega
      have := Int.emod_add_ediv' (b-a) s
      rw [tests.1,←signed] at this
      omega
    · intro h; cases h
  · rintro ⟨positive,reach⟩
    rw [reach,Int.mul_emod_left,Int.mul_ediv_cancel _ nz]
    simp only [true_and,if_pos (show 0 < (n:Int) by omega)]
    rfl

private theorem quotient_exact {d step : UInt64} (nz : 0 < step.toNat) :
    (d % step = 0 ∧ d / step = k) ↔ d.toNat = k.toNat * step.toNat := by
  simp only [←UInt64.toNat_inj,UInt64.toNat_mod,UInt64.toNat_div,show (0:UInt64).toNat = 0 by rfl]
  constructor
  · rintro ⟨mod_,div_⟩
    have := Nat.div_add_mod d.toNat step.toNat
    rw [div_,mod_,Nat.add_zero,Nat.mul_comm] at this
    exact this.symm
  · intro reach
    rw [reach]
    simp [nz]

private theorem wordSteps (neq : first ≠ limit) (nz : p.step ≠ 0) :
    seek first limit p = some k ↔
      p.down = decide (limit < first) ∧ (delta p.down first limit).toNat = k.toNat * p.step.toNat := by
  rw [←quotient_exact (positive nz)]
  simp [seek,neq,and_assoc]

private theorem magnitude (neq : first ≠ limit) (nz : p.step ≠ 0) :
    (p.down = decide (limit < first) ∧ (delta p.down first limit).toNat = k.toNat * p.step.toNat) ↔
      0 < k.toNat ∧ (limit.toNat:Int) - first.toNat = (k.toNat:Int) * stride p := by
  have ne : first.toNat ≠ limit.toNat := by rwa [ne_eq,UInt64.toNat_inj]
  have pos := positive nz
  have forward : first.toNat ≤ limit.toNat → (limit-first).toNat = limit.toNat-first.toNat :=
    fun h => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
  have reverse : limit.toNat ≤ first.toNat → (first-limit).toNat = first.toNat-limit.toNat :=
    fun h => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
  have zero : k.toNat = 0 → k.toNat*p.step.toNat = 0 := by intro h; rw [h,Nat.zero_mul]
  have nonempty : 0 < k.toNat → 0 < k.toNat*p.step.toNat := fun h => Nat.mul_pos h pos
  simp only [delta,stride,Runtime.signed,UInt64.lt_iff_toNat_lt]
  cases p.down <;> simp only [Bool.false_eq_true,↓reduceIte,Int.mul_neg,←Int.natCast_mul]
  all_goals by_cases dir : limit.toNat < first.toNat
  all_goals simp [dir]
  all_goals first | (rw [forward (by omega)]; omega) | (rw [reverse (by omega)]; omega) | omega

theorem seeking (nz : p.step ≠ 0) :
    seek first limit p = some k ↔ firstFalse? .different first.toNat limit.toNat (stride p) = some k.toNat := by
  by_cases eq : first = limit
  · simp [seek,eq,firstFalse?,active,←UInt64.toNat_inj]
  · have ne : (first.toNat:Int) ≠ limit.toNat := by
      have : first.toNat ≠ limit.toNat := by rwa [ne_eq,UInt64.toNat_inj]
      omega
    rw [exactSteps ne (nonzero nz),wordSteps eq nz,magnitude eq nz]

theorem candidate_iff (nz : p.step ≠ 0) :
    candidate first limit p = some k ↔ firstFalse? p.relation first.toNat limit.toNat (stride p) = some k.toNat := by
  unfold candidate
  cases p.relation
  case less => exact ordered_iff nz false false
  case atMost => exact ordered_iff nz false true
  case greater => exact ordered_iff nz true false
  case atLeast => exact ordered_iff nz true true
  case different => exact seeking nz
  case equal =>
    simp only [firstFalse?,active,Option.some.injEq,←UInt64.toNat_inj]
    split <;> split <;> simp only [Option.some.injEq] <;> first | rfl | omega

end ViveProofs.Renderer.Ordered.Trips
