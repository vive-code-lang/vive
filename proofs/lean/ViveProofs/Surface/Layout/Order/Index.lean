-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Edges

/-! The initial worklist contains the roots in declaration order.
    Counts in both directions include repeated fields and payloads. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

def roots (e : TypeEnv) (xs : List String) := xs.filter fun k => (deps e k).isEmpty
def Legal (e : TypeEnv) (xs : List String) := ∀ n ∈ xs, Valid e n

private structure Built (e : TypeEnv) (xs : List String) (acc out : Index) : Prop where
  legal : Legal e xs
  pending : ∀ k, out.queue.pending[k]? = if k ∈ xs then some (deps e k).length else acc.queue.pending[k]?
  ready : out.queue.ready.toList = acc.queue.ready.toList ++ roots e xs
  links : ∀ v k, count out.parents v k = count acc.parents v k + xs.count k * (deps e k).count v

private theorem indexed (xs : List String) (ok : xs.foldlM (declare e) acc = .ok out) :
    Built e xs acc out := by
  induction xs generalizing acc with
  | nil =>
    cases Except.ok.inj ok
    exact ⟨by simp [Legal],by simp,by simp [roots],by simp⟩
  | cons n ns ih =>
    rw [List.foldlM_cons] at ok
    cases eq : declare e acc n with
    | error _ => rw [eq] at ok;cases ok
    | ok idx =>
      rw [eq] at ok
      obtain ⟨valid,one,add⟩ := declare_ok eq
      obtain ⟨rest,pending,ready,links⟩ := ih ok
      refine ⟨List.forall_mem_cons.mpr ⟨valid,rest⟩,?_,?_,?_⟩
      · intro k
        rw [pending,one]
        by_cases same : n = k
        · subst n
          simp [Queue.schedule]
        · simp [Queue.schedule,Std.HashMap.getElem?_insert,same,Ne.symm same]
      · rw [ready,one]
        cases ds : deps e n <;> simp [roots,Queue.schedule,ds]
      · intro v k
        rw [links,add,List.count_cons]
        by_cases eq : n = k <;> simp [eq,Nat.add_mul]
        omega

private theorem indexes (xs : List String) (valid : Legal e xs) (idx) :
    ∃ out, xs.foldlM (declare e) idx = .ok out := by
  induction xs generalizing idx with
  | nil => exact ⟨_,rfl⟩
  | cons n ns ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨next,ok⟩ := can_declare head idx
    rw [List.foldlM_cons,ok]
    exact ih rest next

def Admissible (e : TypeEnv) := ∀ n, Vertex e n → Valid e n

theorem index_iff (e) : (∃ idx, index e = .ok idx) ↔ Admissible e := by
  have eq : Admissible e ↔ Legal e (names e) := by simp [Admissible,Legal]
  rw [eq]
  exact ⟨fun ⟨_,ok⟩ => (indexed _ ok).legal,fun valid => indexes _ valid _⟩

structure Indexed (e : TypeEnv) (idx : Index) : Prop where
  legal : Admissible e
  pending : ∀ k, idx.queue.pending[k]? = if k ∈ names e then some (deps e k).length else none
  ready : idx.queue.ready.toList = roots e (names e)
  links : ∀ v k, count idx.parents v k = (names e).count k * (deps e k).count v

theorem index_model (run : index e = .ok idx) : Indexed e idx := by
  obtain ⟨_,pending,ready,links⟩ := indexed _ run
  exact ⟨(index_iff e).mp ⟨_,run⟩,by simpa using pending,ready,by simpa [count] using links⟩

theorem Indexed.pending_name (h : Indexed e idx) : k ∈ idx.queue.pending ↔ Vertex e k := by
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,h.pending,←vertex]
  split <;> simp_all only [Option.isSome_some,Option.isSome_none,Bool.false_eq_true]

theorem Indexed.parent (h : Indexed e idx) : k ∈ idx.parents.getD v [] ↔ Vertex e k ∧ v ∈ deps e k := by
  rw [←List.count_pos_iff,←count,h.links,←vertex,←List.count_pos_iff,←List.count_pos_iff]
  cases (names e).count k <;> cases (deps e k).count v <;> simp

end ViveProofs.Surface.Layout.Order
