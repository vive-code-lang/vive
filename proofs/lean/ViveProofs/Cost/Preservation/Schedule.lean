-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Queue

/-! The solver’s fresh parent index schedules every invalidated preservation claim before its final scan. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

/-- Each surviving claim is either pending or currently valid. The
    reverse index must requeue it if a later removal invalidates it. -/
structure Scheduled (lookup : Bodies) (work : List Formal) (plan : Plan) (s : Queue) : Prop where
  queue : Synced s
  live : ∀ k ∈ plan, formal k ∈ work
  pending : ∀ k ∈ s.1, formal k ∈ work
  approved : ∀ k ∈ plan, k ∉ s.1 → checks lookup plan k

theorem initial {work : List Formal} (once : work.Nodup) :
    let claims := work.flatMap exits
    Scheduled lookup work (.ofList claims) (claims,.ofList claims) := by
  dsimp
  have sync := Synced.initial (claims_nodup once)
  exact ⟨sync,fun k m=>claims_iff.mp ((sync.queued k).mp m),fun _ m=>claims_iff.mp m,
    fun k m no => (no ((sync.queued k).mp m)).elim⟩

theorem Scheduled.finish (ok : Scheduled lookup work plan ([],queued)) :
    plan.toList.find? (fun k => !checks lookup plan k) = none := by
  apply List.find?_eq_none.mpr
  intro k mem
  have safe := ok.approved k (Std.HashSet.mem_toList.mp mem) (by simp)
  simp [safe]

def Bad (lookup : Bodies) (plan : Plan) (k : Claim) := k ∈ plan ∧ checks lookup plan k = false

theorem Scheduled.keep (ok : Scheduled lookup work plan (k :: rest,queued)) (h : ¬Bad lookup plan k) :
    Scheduled lookup work plan (rest,queued.erase k) := by
  refine ⟨ok.queue.pop,ok.live,fun _ m=>ok.pending _ (List.mem_cons_of_mem _ m),?_⟩
  intro x present clear
  by_cases eq : x = k
  · subst x
    cases e : checks lookup plan k
    · exact (h ⟨present,e⟩).elim
    rfl
  exact ok.approved x present (by simp [eq,clear])

abbrev nextQueue (lookup : Bodies) (work : List Formal) (k : Claim) (todo : List Claim) (queued : Plan) :=
  revisit (parents lookup work) k todo (queued.erase k)

theorem Scheduled.drop (ok : Scheduled lookup work plan (k :: rest,queued)) :
    Scheduled lookup work (plan.erase k) (nextQueue lookup work k rest queued) := by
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

end ViveProofs.Cost.Preservation
