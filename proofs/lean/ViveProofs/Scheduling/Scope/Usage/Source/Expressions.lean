-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Syntax
import ViveProofs.Surface.Rewrite.Tree

namespace ViveProofs.Scheduling.Scope.Usage.Source
open Vive.Surface

open ViveProofs.Surface.Rewrite

/-- Apply the path interpretation pointwise to the corresponding
    source and checked elements of an ordered array. -/
theorem mapped {r : α → β → Prop} {f : α → γ} {g : β → γ} (pair : Paired r xs ys)
    (eq : ∀ y ∈ ys, ∀ x, r x y → f x = g y) : xs.toList.map f = ys.toList.map g := by
  apply List.ext_getElem
  · simpa using pair.1
  · intro i ha hb
    have a : i < xs.size := by simpa using ha
    have b : i < ys.size := by simpa using hb
    simpa using eq _ (Array.getElem_mem b) _ (pair.2 i a b)

private theorem operand {e : Expression p x y} : ofExpr (.awaitTask t x) = ofExpr (.awaitTask t y) := by
  cases e <;> simp [ofExpr]

/-- Renaming calls and annotations keeps all observation names,
    operand order, short-circuit tests and match alternatives. -/
theorem expressions (pair : Expression p x y) : ofExpr x = ofExpr y := by
  cases pair with
  | literal | boolean | name => rfl
  | unary h | field _ h => simp [ofExpr,expressions h]
  | binary a b | index a b => simp [ofExpr,expressions a,expressions b]
  | window a b c => simp [ofExpr,expressions a,expressions b,expressions c]
  | propagate a => simp [ofExpr,expressions a]
  | spawn => simp [ofExpr]
  | awaitTask h => exact operand (e := h)
  | call _ size args =>
    rw [call_paths,call_paths]
    exact congrArg sequence (mapped ⟨size,args⟩ (fun y _mem _ h => expressions h))
  | matchValue x size arms =>
    rw [match_paths,match_paths,expressions x]
    refine congrArg (fun xs => followed _ (choice xs)) ?_
    apply mapped ⟨size,arms⟩
    intro row _mem _ h
    cases h with | mk val => exact expressions val
termination_by sizeOf y
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have lt := Array.sizeOf_lt_of_mem _mem; simp at lt; omega

end ViveProofs.Scheduling.Scope.Usage.Source
