-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Replacement.Settle

/-! At the end of a body's scan, subscriptions use the roots of both
    replacement operands. The last pending body activates the joint
    scalar information from the latest scan of each declaration. -/

namespace ViveProofs.Inference.Discovery.Replacement

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal

private theorem preserves_then (a : Preserves f g) (b : Preserves g h) : Preserves f h :=
  ⟨b.size.trans a.size, fun ok => b.bounded (a.bounded ok), fun σ => (b.models σ).trans (a.models σ)⟩

private structure Watching (q z : Snapshot old) : Prop where
  forest : Preserves q.forest z.forest
  types : z.types = q.types
  todo : z.pending.queue.todo = q.pending.queue.todo

private theorem Watching.then (h : Watching q z) (k : Watching z w) : Watching q w :=
  ⟨preserves_then h.forest k.forest, k.types.trans h.types, k.todo.trans h.todo⟩

private theorem watch (q : Snapshot old) (i : Var) : Watching q (observe i q).2 := by
  refine ⟨(q.forest.find i).preserves, rfl, ?_⟩
  change (if (observe i q).1.isNone then q.pending.subscribe (q.forest.find i).index else q.pending).queue.todo = _
  split
  · exact subscribe_todo ..
  · rfl

private theorem watches (xs : List Edge) (q : Snapshot old) : Watching q (watchReplacements xs q).2 := by
  induction xs generalizing q with
  | nil => exact ⟨⟨rfl, id, fun _ => Iff.rfl⟩, rfl, rfl⟩
  | cons edge xs ih =>
    obtain ⟨a, b⟩ := edge
    have first := (watch q a).then (watch _ b)
    have both := first.then (ih _)
    unfold watchReplacements
    rw [List.forIn_cons]
    exact both

private theorem empty_edges (q : Snapshot old) (empty : q.deferred.isEmpty) : deferredEdges q = [] := by
  have no : q.deferred.toList = [] := List.isEmpty_iff.mp (Std.HashMap.isEmpty_toList.trans empty)
  simp [deferredEdges, Std.HashMap.fold_eq_foldl_toList, no]

/-- At the end of a worklist round, settling the replacement batch
    preserves the original models that satisfy the promoted pairs. -/
theorem finishScan_exact (q : Snapshot old) (last : q.pending.queue.todo = []) (bound : Bounded q.forest.nodes)
    (allocated : Scoped q.forest.nodes.size (deferredEdges q)) (compatible : ∃ σ, joint q.forest (deferredEdges q) σ) :
    Correct q.forest (active q.types q.forest (deferredEdges q)) (.ok (finishScan q).forest) := by
  unfold finishScan
  split
  · rename_i empty
    rw [empty_edges q empty]
    exact ⟨rfl, bound, by simp [active]⟩
  · let edges := deferredEdges q
    let work := q.deferred.getD q.pending.queue.current []
    let z := (watchReplacements work q).2
    have keep := watches work q
    have same : Preserves q.forest z.forest := keep.forest
    have env : z.types = q.types := keep.types
    have empty : z.pending.queue.todo.isEmpty := by rw [show z.pending.queue.todo = [] from keep.todo.trans last]; rfl
    change Correct _ _ (.ok (if z.pending.queue.todo.isEmpty then (settleReplacements edges z).2 else z).forest)
    rw [if_pos empty]
    have model : ∃ σ, joint z.forest edges σ := by simpa only [joint, same.models] using compatible
    have h := settle_exact z edges (same.bounded bound) (same.size.symm ▸ allocated) model
    refine ⟨h.1.trans same.size, h.2.1, ?_⟩
    intro σ
    rw [h.2.2, env]
    simp only [active, scalar, forced, joint, same.models, edges]

/-- Pending assignments complete every scalar component forced by
    their equations. Any aggregate has its earlier independently
    determined type. -/
theorem finishScan_iff (q : Snapshot old) (last : q.pending.queue.todo = []) (bound : Bounded q.forest.nodes)
    (allocated : Scoped q.forest.nodes.size (deferredEdges q)) (compatible : ∃ σ, joint q.forest (deferredEdges q) σ)
    (i : Var) (ty : Ty) :
    observedType (finishScan q).forest i = some ty ↔
      observedType q.forest i = some ty ∨ (q.types.isScalar ty = true ∧ forced q.forest (deferredEdges q) i ty) := by
  rw [observed_iff, ← selected_iff compatible]
  simp only [(finishScan_exact q last bound allocated compatible).2.2, selected]

end ViveProofs.Inference.Discovery.Replacement
