-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Index
import Vive.Core.CallFrame.Checks

/-! The generated parent index schedules every invalidated preservation claim before its queue empties. -/
namespace Vive.Core.CallFrame.Scheduling

theorem seeded_iff {xs : List Formal} : k ∈ (Std.HashSet.ofList (xs.flatMap exits)) ↔ formal k ∈ xs := by
  simp only [Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,claims_iff]

theorem claims_length (xs : List Formal) : (xs.flatMap exits).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,show (exits k).length = 2 from rfl]; omega

theorem claims_nodup (h : (xs : List Formal).Nodup) : (xs.flatMap exits).Nodup := by
  induction xs with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨notin,tail_⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨by simp [exits],ih tail_,?_⟩
    intro x m y mem eq
    subst y
    exact notin ((exits_iff x k).mp m ▸ claims_iff.mp mem)

abbrev Queue := Agenda Claim

/-- The queue contains one entry for each pending claim, independent
    of the multiplicity of edges in the parent index. -/
theorem revisited (ok : Synced (todo,queued)) (k : Claim) (back : Parents) :
    let ps := back.getD (formal k) []
    let out := revisit back k todo queued
    Synced out ∧ (∀ j, j ∈ out.1 ↔ formal j ∈ ps ∨ j ∈ todo) ∧ out.1.length ≤ todo.length + 2*ps.length := by
  dsimp only
  let ps := back.getD (formal k) []
  have eq : revisit back k todo queued = (ps.flatMap exits).foldl send (todo,queued) := by
    simp only [revisit,ps,List.flatMap,List.foldl_flatten,List.foldl_map]
  rw [eq]
  obtain ⟨out,mem,len⟩ := ok.batch (ps.flatMap exits)
  refine ⟨out,fun j => ?_,by simpa only [claims_length] using len⟩
  simpa only [out.queued,ok.queued,claims_iff,List.nil_append] using mem j

/-- Each surviving claim is either pending or currently valid. The
    reverse index must requeue it if a later removal invalidates it. -/
structure Scheduled (lookup : Bodies) (work : List Formal) (plan : Plan) (s : Queue) (view := Observation.slot) : Prop where
  queue : Synced s
  live : ∀ k ∈ plan, formal k ∈ work
  pending : ∀ k ∈ s.1, formal k ∈ work
  approved : ∀ k ∈ plan, k ∉ s.1 → checks lookup plan k view

theorem initial {work : List Formal} (once : work.Nodup) :
    let claims := work.flatMap exits
    Scheduled lookup work (.ofList claims) (claims,.ofList claims) view := by
  dsimp
  have sync := Synced.initial (claims_nodup once)
  exact ⟨sync,fun _ m=>seeded_iff.mp m,fun _ m=>claims_iff.mp m,
    fun k m no => (no ((sync.queued k).mp m)).elim⟩

theorem Scheduled.finish (ok : Scheduled lookup work plan ([],queued) view) :
    CallFrame.closed lookup plan view :=
  List.all_eq_true.mpr fun k mem => ok.approved k (Std.HashSet.mem_toList.mp mem) (by simp)

def Bad (lookup : Bodies) (plan : Plan) (k : Claim) (view := Observation.slot) := k ∈ plan ∧ checks lookup plan k view = false

theorem Scheduled.keep (ok : Scheduled lookup work plan (k :: rest,queued) view) (h : ¬Bad lookup plan k view) :
    Scheduled lookup work plan (rest,queued.erase k) view := by
  refine ⟨ok.queue.pop,ok.live,fun _ m=>ok.pending _ (List.mem_cons_of_mem _ m),?_⟩
  intro x present clear
  by_cases eq : x = k
  · subst x
    cases e : checks lookup plan k view
    · exact (h ⟨present,e⟩).elim
    rfl
  exact ok.approved x present (by simp [eq,clear])

abbrev nextQueue (lookup : Bodies) (work : List Formal) (k : Claim) (todo : List Claim) (queued : Plan) :=
  revisit (parents lookup work) k todo (queued.erase k)

theorem Scheduled.drop (ok : Scheduled lookup work plan (k :: rest,queued) view) :
    Scheduled lookup work (plan.erase k) (nextQueue lookup work k rest queued) view := by
  obtain ⟨queue,more,_⟩ := revisited ok.queue.pop k (parents lookup work)
  refine ⟨queue,fun _ m=>ok.live _ (Std.HashSet.mem_erase.mp m).2,?_,?_⟩
  · intro x mem
    rcases (more x).mp mem with parent | old
    · exact (parent_iff.mp parent).1
    exact ok.pending _ (List.mem_cons_of_mem _ old)
  intro x hit clear
  obtain ⟨ne,member⟩ := Std.HashSet.mem_erase.mp hit
  have missing : formal k ∉ children lookup (formal x) := fun use_ =>
    clear ((more x).mpr (.inl (parent_iff.mpr ⟨ok.live _ member,use_⟩)))
  have before : x ∉ k :: rest := by
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · simp at ne
    exact clear ((more x).mpr (.inr m))
  apply extends_check (ok.approved x member before)
  intro j dep has
  have other : k ≠ j := fun eq => missing (by rwa [eq])
  exact Std.HashSet.mem_erase.mpr ⟨by simp [other],has⟩

theorem Scheduled.closed (ok : Scheduled lookup work plan (todo,queued) view) :
    CallFrame.closed lookup (drain lookup (parents lookup work) plan todo queued view) view := by
  fun_induction drain lookup (parents lookup work) plan todo queued view
  · rw [drain]; exact ok.finish
  · rename_i bad _ ih
    rw [drain,dif_pos bad]
    exact ih ok.drop
  · rename_i valid ih
    rw [drain,dif_neg valid]
    exact ih (ok.keep valid)

end Vive.Core.CallFrame.Scheduling
