-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Walk
import ViveProofs.Surface.Layout.Order.Index
import ViveProofs.Surface.Layout.Cached

/-! Every declaration has a cached layout after successful construction. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

private theorem notice (xs : List String) (mem : k ∈ q.pending) :
    k ∈ (xs.foldl Queue.notify q).pending := by
  induction xs generalizing q with
  | nil => exact mem
  | cons a _ ih => exact ih (Std.HashMap.mem_insert.mpr (.inr mem))

theorem Walk.persist (w : Walk ps e q i xs end_ final_) (mem : k ∈ q.pending) : k ∈ final_.pending := by
  induction w with
  | stop _ => exact mem
  | step _ _ ih => exact ih (notice _ mem)

theorem covered (ok : layoutValues input = .ok ls) : Complete {input with layouts := ls} := by
  obtain ⟨idx,_,_,_,scan,walk,_,all⟩ := (layout_iff input).mp ok
  intro n declared
  exact all _ (walk.persist ((index_model scan).pending_name.mpr declared))

theorem Walk.cache (w : Walk ps e q i xs end_ final_) :
    n ∈ end_.layouts ↔ n ∈ xs ∨ n ∈ e.layouts := by
  induction w with
  | stop _ => simp
  | @step i e xs _ _ q live _ ih =>
    rw [ih,install]
    dsimp only
    rw [Std.HashMap.mem_insert,beq_iff_eq,List.mem_cons]
    by_cases eq : n = q.ready[i]
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem Walk.unrelated (w : Walk ps e q i xs end_ final_) (miss : n ∉ xs) : end_.layouts[n]? = e.layouts[n]? := by
  induction w with
  | stop _ => rfl
  | step _ _ ih =>
    simp only [List.mem_cons,not_or] at miss
    rw [ih miss.2]
    simp [install,Std.HashMap.getElem?_insert,Ne.symm miss.1]

theorem Walk.layout (w : Walk ps e q i xs end_ final_) : end_ = {e with layouts := end_.layouts} := by
  induction w with
  | stop _ => rfl
  | step _ _ ih => exact ih

def Listed (e : TypeEnv) (q : Queue) := ∀ k ∈ q.ready, Vertex e k

private theorem offered (xs : List String) (valid : ∀ x ∈ xs, Vertex e x) (listed : Listed e q) :
    Listed e (xs.foldl Queue.notify q) := by
  induction xs generalizing q with
  | nil => exact listed
  | cons n ns ih =>
    obtain ⟨name,rest⟩ := List.forall_mem_cons.mp valid
    apply ih rest
    intro k mem
    simp only [Queue.notify,Queue.schedule] at mem
    split at mem
    · rcases Array.mem_push.mp mem with old|rfl
      · exact listed _ old
      · exact name
    · exact listed _ mem

theorem Indexed.listed (h : Indexed e idx) : Listed e idx.queue := by
  intro k mem
  rw [←Array.mem_toList,h.ready] at mem
  exact (vertex e).mp (List.mem_filter.mp mem).1

theorem Indexed.release (h : Indexed e idx) (listed : Listed e q) (k) : Listed e (q.release idx.parents k) :=
  offered _ (fun _ mem => (h.parent.mp mem).1) listed

theorem Walk.vertices (h : Walk ps start q i xs end_ final_) (idx_ : Indexed e idx) (links : ps = idx.parents)
    (sorted : Listed e q) : ∀ k ∈ xs, Vertex e k := by
  subst ps
  induction h with
  | stop _ => simp
  | @step i _ _ _ _ q live _ ih =>
    exact List.forall_mem_cons.mpr ⟨sorted _ (Array.getElem_mem live),ih (idx_.release sorted _)⟩

/-- The final cache's domain is precisely the declared aggregate names,
    including unused declarations. -/
theorem domain (ok : layoutValues e = .ok ls) : k ∈ ls ↔ Vertex e k := by
  constructor
  · obtain ⟨idx,_,_,_,seed,walk,rfl,_⟩ := (layout_iff e).mp ok
    have model := index_model seed
    rw [walk.cache]
    rintro (hit|unseen)
    · exact walk.vertices model rfl model.listed _ hit
    · simp [valueTypes] at unseen
  · exact covered ok _

end ViveProofs.Surface.Layout.Order
