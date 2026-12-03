-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Reachable
import Vive.Analysis.Reachable

/-! Characterize the control-flow walk used by the compiler. A successful
    bit mask records exactly the paths from instruction zero. Rejection
    identifies a specific out-of-bounds PC on one of those paths. -/
namespace Vive.ControlFlow
open Analysis.Reachable

abbrev Path (successors : Nat → List Nat) := Reach [0] (fun pc => .ok (successors pc))

theorem Path.entry : Path successors 0 := .root (by simp)
theorem Path.follow (here : Path successors pc) (mem : dst ∈ successors pc) :
    Path successors dst := .step here rfl mem

private abbrev Listed (live : Array Bool) (pending : List Nat) (pc : Nat) :=
  live[pc]? = some true ∨ pc ∈ pending

private structure Frontier (succ : Nat → List Nat) (live : Array Bool) (pending : List Nat) : Prop where
  entry : Listed live pending 0
  path : ∀ n, Listed live pending n → Path succ n
  covers : ∀ n : Nat, live[n]? = some true → ∀ dst ∈ succ n, Listed live pending dst

private theorem Frontier.start : Frontier succ (Array.replicate size false) [0] := by
  have empty (x : Nat) : (Array.replicate size false)[x]? ≠ some true := by
    simp [Array.getElem?_replicate]
  exact ⟨.inr (by simp), fun x hit => List.mem_singleton.mp (hit.resolve_left (empty x)) ▸ Path.entry,
    fun n hit => (empty n hit).elim⟩

private theorem Frontier.skip (s : Frontier succ seen (n::rest)) (marked : seen[n]? = some true) :
    Frontier succ seen rest := by
  have same (x : Nat) : Listed seen rest x ↔ Listed seen (n::rest) x := by
    by_cases eq : x = n <;> simp [Listed,eq,marked]
  exact ⟨(same _).mpr s.entry, fun x hit => s.path x ((same x).mp hit),
    fun n hit dst target => (same dst).mpr (s.covers n hit dst target)⟩

private theorem Frontier.visit (s : Frontier succ seen (n::rest)) (h : n < seen.size) :
    Frontier succ (seen.set n true) (succ n ++ rest) := by
  let marked := seen.set n true
  have at_ (x : Nat) : marked[x]? = some true ↔ x = n ∨ seen[x]? = some true := by
    by_cases eq : x = n <;> simp [marked,eq,Ne.symm]
  have more (x : Nat) : Listed marked (succ n ++ rest) x ↔ Listed seen (n::rest) x ∨ x ∈ succ n := by
    unfold Listed
    rw [at_,List.mem_cons,List.mem_append]
    simp only [or_assoc,or_comm,or_left_comm]
  have active := s.path n (.inr List.mem_cons_self)
  refine ⟨(more _).mpr (.inl s.entry), ?_, ?_⟩
  · intro x reached
    exact ((more _).mp reached).elim (s.path x) active.follow
  · intro x hit k edge
    rcases (at_ _).mp hit with rfl | old
    · exact (more _).mpr (.inr edge)
    · exact (more _).mpr (.inl (s.covers _ old k edge))

structure Exact (size : Nat) (successors : Nat → List Nat) (live : Array Bool) : Prop where
  length : live.size = size
  marked : ∀ pc : Nat, live[pc]? = some true ↔ Path successors pc

private theorem Frontier.done (s : Frontier succ live []) : Exact live.size succ live := by
  refine ⟨rfl,fun pc => ⟨fun h => s.path pc (.inl h), fun path => ?_⟩⟩
  induction path with
  | root top =>
    cases List.mem_singleton.mp top
    simpa [Listed] using s.entry
  | step _ edge member ih =>
    cases Except.ok.inj edge
    simpa [Listed] using s.covers _ ih _ member

private def Spec (size : Nat) (succ : Nat → List Nat) : Except Nat (Array Bool) → Prop
  | .ok live => Exact size succ live
  | .error pc => Path succ pc ∧ size ≤ pc

private theorem frontier_spec (s : Frontier succ live pending) :
    Spec live.size succ (visit succ live pending) := by
  fun_induction visit succ live pending with
  | case1 => rw [visit]; exact s.done
  | case2 _ _ _ bound hit ih =>
    rw [visit,dif_pos bound,if_pos hit]
    exact ih (s.skip (by simp [bound,hit]))
  | case3 _ _ _ bound fresh ih =>
    rw [visit,dif_pos bound,if_neg fresh]
    simpa using ih (s.visit bound)
  | case4 _ _ _ beyond =>
    rw [visit,dif_neg beyond]
    exact ⟨s.path _ (.inr List.mem_cons_self),Nat.le_of_not_gt beyond⟩

private theorem spec : Spec size succ (reachable size succ) := by
  simpa only [reachable,Array.size_replicate] using frontier_spec (Frontier.start (size := size) (succ := succ))

theorem reachable_exact (ran : reachable size succ = .ok bits) : Exact size succ bits := by
  simpa only [ran,Spec] using spec (size := size) (succ := succ)

theorem reachable_error (ran : reachable size succ = .error pc) : Path succ pc ∧ size ≤ pc := by
  simpa only [ran,Spec] using spec (size := size) (succ := succ)

theorem Exact.bounded (s : Exact size succ bits) (path : Path succ pc) : pc < size := by
  rw [←s.length]
  exact (Array.getElem?_eq_some_iff.mp ((s.marked pc).mpr path)).1

/-- Exact admission of a graph. Invalid edges outside the reachable
    component are immaterial. The empty graph refuses at entry zero. -/
theorem reachable_iff : (reachable size succ).isOk ↔ ∀ n, Path succ n → n < size := by
  cases h : reachable size succ with
  | ok _ => exact ⟨fun _ _ => (reachable_exact h).bounded,fun _ => rfl⟩
  | error n =>
    obtain ⟨here,invalid⟩ := reachable_error h
    exact ⟨fun no => by contradiction,fun bound => (Nat.not_lt_of_le invalid (bound n here)).elim⟩

end Vive.ControlFlow
