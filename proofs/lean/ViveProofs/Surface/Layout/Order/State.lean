-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Coverage
import ViveProofs.Surface.Layout.Order.Debt
import ViveProofs.Surface.Layout.Order.Queue

/-! The worklist invariant relates the queue to fulfilled dependencies
    and its processed prefix to installed layouts. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

def Keyed (e : TypeEnv) (q : Queue) := ∀ k, k ∈ q.pending ↔ Vertex e k

private theorem keyed_notice (h : Keyed e q) (xs : List String) (valid : ∀ k ∈ xs, Vertex e k) :
    Keyed e (xs.foldl Queue.notify q) := by
  induction xs generalizing q with
  | nil => exact h
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    refine ih ?_ tail
    intro k
    change k ∈ q.pending.insert n _ ↔ _
    rw [Std.HashMap.mem_insert,beq_iff_eq,h k]
    exact ⟨fun x => x.elim (fun eq => eq ▸ head) id,.inr⟩

theorem Keyed.release (h : Keyed e q) (idx_ : Indexed e idx) (n) : Keyed e (q.release idx.parents n) :=
  keyed_notice h _ (fun _ key => (idx_.parent.mp key).1)

/-- The installed names are exactly the visited prefix. Each indexed
    vertex appears once in the full queue when all its children have
    been installed. Pending counts include each missing occurrence. -/
structure State (e : TypeEnv) (ls : LayoutTable) (q : Queue) (i : Nat) : Prop where
  cursor : i ≤ q.ready.size
  keyed : Keyed e q
  listed : Listed e q
  waiting : ∀ n, Vertex e n → Waiting q n (debt e ls n)
  installed : ∀ k, k ∈ ls ↔ k ∈ q.ready.toList.take i

theorem Indexed.start (h : Indexed e idx) (unique : Distinct e) : State e {} idx.queue 0 := by
  refine ⟨Nat.zero_le _,fun _ => h.pending_name,h.listed,?_,by simp⟩
  intro k mem
  have key := (vertex _).mpr mem
  rw [debt,missing_empty]
  refine ⟨by rw [h.pending,if_pos key],?_⟩
  rw [h.ready]
  by_cases leaf : deps e k = []
  · rw [leaf]
    apply count_one (List.Pairwise.filter _ unique)
    exact List.mem_filter.mpr ⟨key,by simp [leaf]⟩
  · simp [frequency,leaf,roots,List.count_eq_zero]

theorem State.once (s : State e ls q i) : q.ready.toList.Nodup := by
  apply (once_iff _).mpr
  intro k
  by_cases mem : k ∈ q.ready.toList
  · rw [(s.waiting k (s.listed _ (Array.mem_toList.mp mem))).frequency]
    unfold frequency
    split <;> omega
  · rw [List.count_eq_zero.mpr mem]
    omega

theorem State.ready (s : State e ls q i) (k : String) :
    k ∈ q.ready ↔ Vertex e k ∧ debt e ls k = 0 := by
  by_cases key : Vertex e k
  · rw [←Array.mem_toList,←List.count_pos_iff,(s.waiting k key).frequency]
    by_cases unpaid : debt e ls k = 0 <;> simp [frequency,key,unpaid]
  · exact iff_of_false (fun mem => key (s.listed _ mem)) (fun ok => key ok.1)

theorem State.fresh (s : State e ls q i) (live : i < q.ready.size) : q.ready[i] ∉ ls := by
  rw [s.installed]
  have seen := s.once
  rw [←List.take_append_drop i q.ready.toList] at seen
  have separate := (List.pairwise_append.mp seen).2.2
  have current : q.ready[i] ∈ q.ready.toList.drop i := by
    rw [List.drop_eq_getElem_cons (l := q.ready.toList) live]
    exact .head _
  intro old
  exact separate _ old _ current rfl

theorem State.available (s : State e ls q i) (live : i < q.ready.size) :
    Vertex e q.ready[i] ∧ ∀ k, Dependency e k q.ready[i] → k ∈ ls := by
  rw [←debt_free,←s.ready]
  exact Array.getElem_mem live

private theorem release (h : Indexed e idx) (unique : Distinct e) (s : State e ls q i) (fresh : k ∉ ls)
    (v) (key : Vertex e n) : Waiting (q.release idx.parents k) n (debt e (ls.insert k v) n) := by
  have links := h.links_eq (child := k) unique key
  have count := missing_insert fresh (deps e n) v
  rw [←links] at count
  change debt e (ls.insert k v) n + (idx.parents.getD k []).count n = debt e ls n at count
  have done := (s.waiting n key).decrement (idx.parents.getD k []) (by omega)
  rw [←count,Nat.add_sub_cancel_right] at done
  exact done

theorem State.advance (s : State e ls q i) (h : Indexed e idx) (unique : Distinct e)
    (live : i < q.ready.size) (v) :
    State e (ls.insert q.ready[i] v) (q.release idx.parents q.ready[i]) (i+1) := by
  obtain ⟨tail,ext⟩ := release_append idx.parents q.ready[i] q
  have fit : i + 1 ≤ q.ready.toList.length := live
  refine ⟨?_,s.keyed.release h _,h.release s.listed _,fun _ key => release h unique s (s.fresh live) v key,?_⟩
  · change i + 1 ≤ (q.release idx.parents q.ready[i]).ready.toList.length
    rw [ext,List.length_append];omega
  intro name
  rw [ext,List.take_append_of_le_length fit,
    List.take_succ_eq_append_getElem (l := q.ready.toList) live,List.mem_append,List.mem_singleton,
    Std.HashMap.mem_insert,beq_iff_eq,s.installed]
  exact ⟨fun h => h.elim (fun x => .inr x.symm) .inl,fun h => h.elim .inr (fun x => .inl x.symm)⟩

theorem State.stop (s : State e ls q i) (end_ : q.ready.size ≤ i) :
    k ∈ ls ↔ Vertex e k ∧ ∀ child, Dependency e child k → child ∈ ls := by
  rw [s.installed, List.take_of_length_le end_,Array.mem_toList,s.ready,debt_free]

end ViveProofs.Surface.Layout.Order
