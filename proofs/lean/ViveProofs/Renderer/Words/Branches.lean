-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Branches
import Vive.Core.StoredWordBounds

/-! An erased post-addition overflow guard. All incoming edges compute
    a sum within the word range. The smaller operand still denotes its
    original value when the comparison is reached. -/
namespace ViveProofs.Renderer.Words.Branches
open Vive.Core Reference StoredWord.Addition Native.ScalarC.Branches
open Vive.Analysis (Visit)
variable {q : CheckedProc} {policy : RunPolicy} {pc pred : Nat} {s t : Slots} {plan : StoredWord.Plan q}
variable {x y : Arg} {a b : UInt64}

private theorem enters (step : RawStep q policy pred s pc t) :
    ∃ ins, q.code[pred]? = some ins ∧ reaches pc ins := by
  cases step <;> refine ⟨_,by assumption,?_⟩ <;> simp [reaches] <;> split <;> simp

private theorem incoming (cert : followsAdd q fits pc left right)
    (hit : q.code[pred]? = some ins) (at_ : reaches pc ins) : addend fits pred left right ins := by
  have h := Vive.Analysis.Indexed.allArray_at (Bool.and_eq_true_iff.mp cert).2 hit
  simpa [at_] using h

private theorem addition (visit : Visit (RawStep q policy) start pred s) (fits : fitsSum plan pred x y)
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) : (a+b).toNat = a.toNat+b.toNat := by
  rcases Bool.or_eq_true_iff.mp fits with cap | gap
  · exact noWrap visit cap left right
  · rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (GapPlan.Comparison.fits visit left right gap)

theorem monotoneStep (cert : followsAdd q fits pc x y) (step : RawStep q policy pred s pc t)
    (safe : ∀ u v a b, fits pred u v → readArg s u = .ok a → readArg s v = .ok b → (a+b).toNat = a.toNat+b.toNat)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : a ≤ b := by
  obtain ⟨ins,hit,edge⟩ := enters step
  exact added hit (incoming cert hit edge) step safe left right

theorem monotone (cert : afterAdd plan pc x y) (visit : Visit (RawStep q policy) start pc t)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : a ≤ b := by
  cases visit with
  | entry => simp [afterAdd,followsAdd] at cert
  | next path step =>
    exact monotoneStep cert step (fun _ _ _ _ fit a b => addition path fit a b) left right

theorem decided (cert : decision plan pc cmp x y = some flag) (visit : Visit (RawStep q policy) start pc t)
    (left : readArg t x = .ok a) (right : readArg t y = .ok b) : cmp.eval a b = flag := by
  cases first : plan.comparison? pc cmp x y with
  | some dir =>
    simp [decision,first] at cert
    exact cert ▸ plan.comparison_on_visit visit first left right
  | none =>
    simp only [decision,first] at cert
    split at cert
    · rename_i h
      cases cert
      rw [h.1,IR.Cmp.eval,decide_eq_true_eq]
      exact monotone h.2 visit left right
    · exact GapPlan.Comparison.decides visit left right cert

end ViveProofs.Renderer.Words.Branches
