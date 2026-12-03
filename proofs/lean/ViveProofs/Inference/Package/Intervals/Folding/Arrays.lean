-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Read

/-! An array traversal visits each child with the same solved
    annotations. Its interval predicate conjoins the predicates of
    the visited children. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

open Constants (Fold)

namespace Computes

private theorem foldl (xs : List α) (v : β) (r : β → α → Fold β) (s : β → α → Condition β)
    (h : ∀ a ∈ xs, ∀ b, Computes g (r b a) (s b a)) :
    Computes g (xs.foldlM r v) (xs.foldlM s v) := by
  induction xs generalizing v with
  | nil => exact pure v
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    exact (h x (.head _) v).then_ fun y => ih y (fun a mem => h a (.tail _ mem))

theorem mapM (xs : Array α) (r : α → Fold β) (s : α → Condition β)
    (h : ∀ a ∈ xs, Computes g (r a) (s a)) : Computes g (xs.mapM r) (xs.mapM s) := by
  rw [Array.mapM_eq_foldlM,Array.mapM_eq_foldlM,← Array.foldlM_toList,← Array.foldlM_toList]
  apply foldl
  intro a mem b
  exact (h a (Array.mem_toList.mp mem)).map b.push

private theorem list_for (xs : List α) (v : β) (r : (a : α) → a ∈ xs → β → Fold (ForInStep β))
    (s : (a : α) → a ∈ xs → β → Condition (ForInStep β)) (h : ∀ a p y, Computes g (r a p y) (s a p y)) :
    Computes g (forIn' xs v r) (forIn' xs v s) := by
  induction xs generalizing v with
  | nil => rw [List.forIn'_nil,List.forIn'_nil]; exact pure v
  | cons a xs ih =>
    rw [List.forIn'_cons,List.forIn'_cons]
    apply (h a (.head _) v).then_
    intro step
    cases step with
    | done b => exact pure b
    | yield b => exact ih b _ _ (fun x _ y => h x _ y)

theorem array_for (xs : Array α) (v : β) (r : (a : α) → a ∈ xs → β → Fold (ForInStep β))
    (s : (a : α) → a ∈ xs → β → Condition (ForInStep β)) (h : ∀ a p y, Computes g (r a p y) (s a p y)) :
    Computes g (forIn' xs v r) (forIn' xs v s) := by
  have loop := list_for xs.toList v (fun x mem => r x (by simpa using mem)) (fun x mem => s x (by simpa using mem))
    (fun x _ y => h x _ y)
  rw [Array.forIn'_toList,Array.forIn'_toList] at loop
  exact loop

end Computes

end ViveProofs.Inference.Package.Intervals.Folding
