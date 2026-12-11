-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Reachable
import Vive.Analysis.Reachable.Fold

/-! A successful graph walk marks exactly the vertices reachable from
    its roots. Rejection identifies a refused or out-of-range vertex on
    one of those paths. Control-flow analysis starts at instruction zero. -/
namespace Vive.ControlFlow
open Analysis.Reachable

/-- Include paths of length zero from each root. -/
abbrev PathFrom (roots : List Nat) (successors : Nat → List Nat) := Reach roots (fun pc => .ok (successors pc))
abbrev Path (successors : Nat → List Nat) := PathFrom [0] successors

theorem Path.entry : Path successors 0 := .root (by simp)
theorem Path.follow (here : Path successors pc) (mem : dst ∈ successors pc) :
    Path successors dst := .step here rfl mem

private abbrev Listed (live : Array Bool) (pending : List Nat) (pc : Nat) :=
  live[pc]? = some true ∨ pc ∈ pending

private structure Frontier (roots : List Nat) (succ : Nat → List Nat) (live : Array Bool) (pending : List Nat) : Prop where
  entries : ∀ n ∈ roots, Listed live pending n
  path : ∀ n, Listed live pending n → PathFrom roots succ n
  covers : ∀ n : Nat, live[n]? = some true → ∀ dst ∈ succ n, Listed live pending dst

private theorem Frontier.start : Frontier roots succ (Array.replicate size false) roots := by
  have empty (x : Nat) : (Array.replicate size false)[x]? ≠ some true := by
    simp [Array.getElem?_replicate]
  exact ⟨fun _ h => .inr h, fun x hit => .root (hit.resolve_left (empty x)),
    fun n hit => (empty n hit).elim⟩

private theorem Frontier.skip (s : Frontier roots succ seen (n::rest)) (marked : seen[n]? = some true) :
    Frontier roots succ seen rest := by
  have same (x : Nat) : Listed seen rest x ↔ Listed seen (n::rest) x := by
    by_cases eq : x = n <;> simp [Listed,eq,marked]
  exact ⟨fun x h => (same x).mpr (s.entries x h), fun x hit => s.path x ((same x).mp hit),
    fun n hit dst target => (same dst).mpr (s.covers n hit dst target)⟩

private theorem Frontier.visit (s : Frontier roots succ seen (n::rest)) (h : n < seen.size) :
    Frontier roots succ (seen.set n true) (succ n ++ rest) := by
  let marked := seen.set n true
  have at_ (x : Nat) : marked[x]? = some true ↔ x = n ∨ seen[x]? = some true := by
    by_cases eq : x = n <;> simp [marked,eq,Ne.symm]
  have more (x : Nat) : Listed marked (succ n ++ rest) x ↔ Listed seen (n::rest) x ∨ x ∈ succ n := by
    unfold Listed
    rw [at_,List.mem_cons,List.mem_append]
    simp only [or_assoc,or_comm,or_left_comm]
  have active := s.path n (.inr List.mem_cons_self)
  refine ⟨fun x h => (more x).mpr (.inl (s.entries x h)), ?_, ?_⟩
  · intro x reached
    exact ((more _).mp reached).elim (s.path x) (.step active rfl ·)
  · intro x hit k edge
    rcases (at_ _).mp hit with rfl | old
    · exact (more _).mpr (.inr edge)
    · exact (more _).mpr (.inl (s.covers _ old k edge))

/-- The reached vertices are exactly those on paths from the roots.
    Feasible control flow starts at instruction zero. -/
structure Exact (size : Nat) (successors : Nat → List Nat) (live : Array Bool)
    (roots : List Nat := [0]) : Prop where
  length : live.size = size
  marked : ∀ pc : Nat, live[pc]? = some true ↔ PathFrom roots successors pc

private theorem Frontier.done (s : Frontier roots succ live []) : Exact live.size succ live roots := by
  refine ⟨rfl,fun pc => ⟨fun h => s.path pc (.inl h), fun path => ?_⟩⟩
  induction path with
  | root top => simpa [Listed] using s.entries _ top
  | step _ edge member ih =>
    cases Except.ok.inj edge
    simpa [Listed] using s.covers _ ih _ member

abbrev children (next : Nat → Option (List Nat)) (pc : Nat) := (next pc).getD []
def Permits (next : Nat → Option (List Nat)) (seen : Array Bool) :=
  ∀ pc : Nat, seen[pc]? = some true → (next pc).isSome

private theorem Permits.add (h : Permits next seen) (bound : n < seen.size) (hit : next n = some cs) :
    Permits next (seen.set n true) := by
  intro pc listed
  by_cases eq : pc = n
  · simp [eq,hit]
  exact h _ (by simpa [Ne.symm eq] using listed)

private def Spec (roots : List Nat) (size : Nat) (next : Nat → Option (List Nat)) : Except Nat (Array Bool) → Prop
  | .ok live => Exact size (children next) live roots ∧ Permits next live
  | .error pc => PathFrom roots (children next) pc ∧ (size ≤ pc ∨ next pc = none)

private theorem frontier_spec (s : Frontier roots (children next) live pending) (ok : Permits next live) :
    Spec roots live.size next (visitWith next live pending) := by
  fun_induction visitWith next live pending with
  | case1 => rw [visitWith]; exact ⟨s.done,ok⟩
  | case2 _ _ _ bound hit ih =>
    rw [visitWith,dif_pos bound,if_pos hit]
    exact ih (s.skip (by simp [bound,hit])) ok
  | case3 _ _ _ bound fresh rejected =>
    rw [visitWith,dif_pos bound,if_neg fresh,rejected]
    exact ⟨s.path _ (.inr List.mem_cons_self),.inr rejected⟩
  | case4 _ _ _ bound fresh cs found ih =>
    rw [visitWith,dif_pos bound,if_neg fresh,found]
    have step := s.visit bound
    simp only [children,found,Option.getD_some] at step
    simpa using ih step (ok.add bound found)
  | case5 _ _ _ beyond =>
    rw [visitWith,dif_neg beyond]
    exact ⟨s.path _ (.inr List.mem_cons_self),.inl (Nat.le_of_not_gt beyond)⟩

private theorem spec : Spec roots size next (visitWith next (Array.replicate size false) roots) := by
  simpa only [Array.size_replicate] using
    frontier_spec (Frontier.start (roots:=roots) (size:=size) (succ:=children next))
      (by simp [Permits,Array.getElem?_replicate])

theorem visitWith_exact (ran : visitWith next (Array.replicate size false) roots = .ok bits) :
    Exact size (children next) bits roots ∧ Permits next bits := by
  simpa only [ran,Spec] using spec (roots:=roots) (size:=size) (next:=next)

theorem visitWith_error (ran : visitWith next (Array.replicate size false) roots = .error pc) :
    PathFrom roots (children next) pc ∧ (size ≤ pc ∨ next pc = none) := by
  simpa only [ran,Spec] using spec (roots:=roots) (size:=size) (next:=next)

theorem visit_exact (ran : visit succ (Array.replicate size false) roots = .ok bits) : Exact size succ bits roots :=
  (visitWith_exact (next := fun i => some (succ i)) ran).1

theorem visit_error (ran : visit succ (Array.replicate size false) roots = .error pc) :
    PathFrom roots succ pc ∧ size ≤ pc := by
  obtain ⟨path,beyond|bad⟩ := visitWith_error (next := fun i => some (succ i)) ran
  · exact ⟨path,beyond⟩
  · contradiction

theorem reachableWith_exact (ran : reachableWith size next = .ok bits) :
    Exact size (children next) bits ∧ Permits next bits := visitWith_exact ran

theorem reachableWith_error (ran : reachableWith size next = .error pc) :
    Path (children next) pc ∧ (size ≤ pc ∨ next pc = none) := visitWith_error ran

theorem reachable_exact (ran : reachable size succ = .ok bits) : Exact size succ bits := visit_exact ran

theorem reachable_error (ran : reachable size succ = .error pc) : Path succ pc ∧ size ≤ pc := visit_error ran

theorem Exact.bounded (s : Exact size succ bits roots) (path : PathFrom roots succ pc) : pc < size := by
  rw [←s.length]
  exact (Array.getElem?_eq_some_iff.mp ((s.marked pc).mpr path)).1

/-- A walk from any set of roots succeeds exactly when the vertices
    reached from that set fit inside the mask. -/
theorem visit_iff : (visit succ (Array.replicate size false) roots).isOk ↔
    ∀ n, PathFrom roots succ n → n < size := by
  cases h : visit succ (Array.replicate size false) roots with
  | ok _ => exact ⟨fun _ _ => (visit_exact h).bounded,fun _ => rfl⟩
  | error n =>
    obtain ⟨here,invalid⟩ := visit_error h
    exact ⟨fun no => by contradiction,fun bound => (Nat.not_lt_of_le invalid (bound n here)).elim⟩

/-- Exact admission of a graph. Invalid edges outside the reachable
    component are immaterial. The empty graph refuses at entry zero. -/
theorem reachable_iff : (reachable size succ).isOk ↔ ∀ n, Path succ n → n < size := visit_iff

end Vive.ControlFlow
