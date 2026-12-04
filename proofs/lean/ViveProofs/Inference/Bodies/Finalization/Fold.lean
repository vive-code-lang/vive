-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Query

/-! A traversal resolves one cell per source item and
    constructs its output in declaration order. The pure
    result reads those cells from an arbitrary model. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

namespace Query

variable {α β : Type}

theorem fold {act : β → α → Solve β} {g : β → α → Assignment → β} {cell_ : α → Var}
    (h : ∀ b a, Query (act b a) [cell_ a] (g b a)) (xs : List α) (b : β) :
    Query (xs.foldlM act b) (xs.map cell_) (fun σ => xs.foldl (fun v a => g v a σ) b) := by
  induction xs generalizing b with
  | nil => exact Query.pure b
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (h b x).bind ih

theorem sequence {act : α → Solve β} {g : α → Assignment → β} {cell_ : α → Var}
    (h : ∀ a, Query (act a) [cell_ a] (g a)) (xs : List α) :
    Query (xs.mapM act) (xs.map cell_) (fun σ => xs.map (fun a => g a σ)) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact Query.pure []
  | cons x xs ih =>
    rw [List.mapM_cons]
    simp only [bind_pure_comp]
    exact (h x).bind fun v => ih.map (List.cons v)

theorem array {act : α → Solve β} {g : α → Assignment → β} {cell_ : α → Var}
    (h : ∀ a, Query (act a) [cell_ a] (g a)) (xs : Array α) :
    Query (xs.mapM act) (xs.toList.map cell_) (fun σ => xs.map (fun a => g a σ)) := by
  rw [Array.mapM_eq_mapM_toList]
  have read := (sequence h xs.toList).map List.toArray
  simpa only [←Array.toList_map,Array.toArray_toList] using read

end Query

end ViveProofs.Inference.Bodies.Finalization
