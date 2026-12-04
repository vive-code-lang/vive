-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Path

/-! All pre-test comparisons up to the final test are
    representable. The source comparison and the C lap clock
    therefore have identical branch polarity at each visit. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native.ViewC.Ordinal
open Renderer.Views.Ordinal (Opened FinalTest Holds number)
open Optimizer.Elision (Form)
variable {x y count : UInt64}

private theorem initial (open_ : Opened l start x y count) :
    0 ≤ (x.toNat:Int)+l.trip.phase ∧ (x.toNat:Int)+l.trip.phase < UInt64.size := by
  obtain ⟨_,check,_⟩ := Option.bind_eq_some.mp open_.count
  unfold guard at check
  split at check
  · rename_i ok
    simpa [Loops.Counting.inWord] using (Bool.and_eq_true_iff.mp ok).2
  · contradiction

private theorem range (open_ : Opened l start x y count) (final : FinalTest l x y count j) (le : i ≤ j) :
    let v := (x.toNat:Int)+l.trip.phase+(i:Int)*l.trip.step
    0 ≤ v ∧ v < UInt64.size := by
  have a := initial open_
  have b := l.trip.last_in_word open_.count final.ordinal
  have lt : (i:Int) ≤ j := Int.ofNat_le.mpr le
  dsimp at a b ⊢
  by_cases forward : 0 ≤ l.trip.step
  · have := Int.mul_le_mul_of_nonneg_right lt forward
    have := Int.mul_nonneg (Int.ofNat_nonneg i) forward
    omega
  · have step : l.trip.step ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonpos_right lt step
    have := Int.mul_le_mul_of_nonpos_right (Int.ofNat_nonneg i) step
    omega

theorem compare {test_ : Native.ViewC.Ordinal.Test} (opened : Opened l start x y count) (pre : l.trip.postTest = false) (final : FinalTest l x y count j)
    (h : Holds row start j lap s) (match_ : test_.matches_ l row.fields)
    (left : readArg s test_.left = .ok a) (right : readArg s test_.right = .ok b) :
    test_.relation.holds a.toNat b.toNat ↔ lap < count.toNat := by
  simp only [Native.ViewC.Ordinal.Test.matches_,Bool.and_eq_true,beq_iff_eq] at match_
  have hi := h.describes.read match_.1.1 left
  have low := h.describes.read match_.1.2 right
  simp only [number,Schedule.test,Form.eval_plus,Form.eval_literal,opened.start,Int.one_mul] at hi
  simp only [number,opened.stop,Int.mul_zero,Int.add_zero] at low
  have inside := range opened final h.through
  have exact_ := hi.exact_ inside.1 inside.2
  have bval : b.toNat = y.toNat := low.exact_ (by omega) (Int.ofNat_lt.mpr y.toNat_lt)
  have eq : (a.toNat:Int) = (x.toNat:Int)+l.trip.phase+(lap:Int)*l.trip.step := by dsimp at inside; omega
  have n : count.toNat = j := by simpa [pre] using final.ordinal
  rw [match_.2,bval,n]
  have same : l.trip.relation.holds a.toNat y.toNat ↔ l.trip.testHolds x.toNat y.toNat lap := by
    unfold Loops.Trip.testHolds
    rw [←eq]
    cases l.trip.relation <;> simp [IR.WordRelation.holds,Loops.Counting.active] <;> omega
  rw [same]
  by_cases atEnd : lap = j
  · simp [atEnd,final.stop]
  · have lt : lap < j := by have := h.through; omega
    exact iff_of_true (final.earlier lap lt) lt

end ViveProofs.Renderer.Views.Iteration
