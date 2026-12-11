-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Reachable
import Vive.Analysis.Reachable.Fold

/-! A successful graph walk marks exactly the vertices reachable from
    its roots. Rejection identifies a refused or out-of-range vertex on
    one of those paths. Control-flow analysis starts at instruction zero. -/
namespace Vive.ControlFlow
open Analysis.Reachable

/-- Include paths of length zero from each root. -/
abbrev PathFrom (roots : List α) (successors : α → List α) := Reach roots (fun pc => .ok (successors pc))
abbrev Path (successors : Nat → List Nat) := PathFrom [0] successors

theorem Path.entry : Path successors 0 := .root (by simp)
theorem Path.follow (here : Path successors pc) (mem : dst ∈ successors pc) :
    Path successors dst := .step here rfl mem

/-- The reached vertices are exactly those on paths from the roots.
    Feasible control flow starts at instruction zero. -/
structure Exact (size : Nat) (successors : Nat → List Nat) (live : Array Bool)
    (roots : List Nat := [0]) : Prop where
  length : live.size = size
  marked : ∀ pc : Nat, live[pc]? = some true ↔ PathFrom roots successors pc

abbrev children (next : α → Option (List α)) (pc : α) := (next pc).getD []

def Permits (next : Nat → Option (List Nat)) (seen : Array Bool) :=
  ∀ pc : Nat, seen[pc]? = some true → (next pc).isSome

section Indexed
variable {α : Type} {index : α → Nat} {roots pending : List α} {succ : α → List α}
  {next : α → Option (List α)} {live seen : Array Bool}

private abbrev Listed (index : α → Nat) (live : Array Bool) (pending : List α) (pc : α) :=
  live[index pc]? = some true ∨ pc ∈ pending

private structure Frontier (index : α → Nat) (roots : List α) (succ : α → List α)
    (live : Array Bool) (pending : List α) : Prop where
  entries : ∀ n ∈ roots, Listed index live pending n
  path : ∀ n, Listed index live pending n → PathFrom roots succ n
  covers : ∀ n, live[index n]? = some true → ∀ dst ∈ succ n, Listed index live pending dst

private theorem Frontier.start : Frontier index roots succ (Array.replicate size false) roots := by
  have empty (x : α) : (Array.replicate size false)[index x]? ≠ some true := by
    simp [Array.getElem?_replicate]
  exact ⟨fun _ h => .inr h, fun x hit => .root (hit.resolve_left (empty x)),
    fun n hit => (empty n hit).elim⟩

private theorem Frontier.skip (s : Frontier index roots succ seen (n::rest)) (marked : seen[index n]? = some true) :
    Frontier index roots succ seen rest := by
  have same (x : α) : Listed index seen rest x ↔ Listed index seen (n::rest) x := by
    by_cases eq : index x = index n
    · simp [Listed,eq,marked]
    · have diff : x ≠ n := fun h => eq (congrArg index h)
      simp [Listed,diff]
  exact ⟨fun x h => (same x).mpr (s.entries x h), fun x hit => s.path x ((same x).mp hit),
    fun n hit dst target => (same dst).mpr (s.covers n hit dst target)⟩

private theorem marked_set (inj : ∀ x y, index x = index y → x = y) (h : index n < seen.size) (x : α) :
    (seen.set (index n) true)[index x]? = some true ↔ x = n ∨ seen[index x]? = some true := by
  by_cases eq : index x = index n
  · simp [inj _ _ eq]
  · have diff : x ≠ n := fun same => eq (congrArg index same)
    simp [diff,Ne.symm eq]

private theorem Frontier.visit (s : Frontier index roots succ seen (n::rest))
    (inj : ∀ x y, index x = index y → x = y) (h : index n < seen.size) :
    Frontier index roots succ (seen.set (index n) true) (succ n ++ rest) := by
  let marked := seen.set (index n) true
  have more (x : α) : Listed index marked (succ n ++ rest) x ↔ Listed index seen (n::rest) x ∨ x ∈ succ n := by
    unfold Listed marked
    rw [marked_set inj h,List.mem_cons,List.mem_append]
    simp only [or_assoc,or_comm,or_left_comm]
  have active := s.path n (.inr List.mem_cons_self)
  refine ⟨fun x h => (more x).mpr (.inl (s.entries x h)), ?_, ?_⟩
  · intro x reached
    exact ((more _).mp reached).elim (s.path x) (.step active rfl ·)
  · intro x hit k edge
    rcases (marked_set inj h _).mp hit with rfl | old
    · exact (more _).mpr (.inr edge)
    · exact (more _).mpr (.inl (s.covers _ old k edge))

private theorem Frontier.done (s : Frontier index roots succ live []) (pc : α) :
    live[index pc]? = some true ↔ PathFrom roots succ pc := by
  refine ⟨fun h => s.path pc (.inl h), fun path => ?_⟩
  induction path with
  | root top => simpa [Listed] using s.entries _ top
  | step _ edge member ih =>
    cases Except.ok.inj edge
    simpa [Listed] using s.covers _ ih _ member

private def Admitted (index : α → Nat) (next : α → Option (List α)) (seen : Array Bool) :=
  ∀ pc, seen[index pc]? = some true → (next pc).isSome

private def Spec (index : α → Nat) (roots : List α) (size : Nat) (next : α → Option (List α)) :
    Except α (Array Bool) → Prop
  | .ok live => live.size = size ∧
      (∀ pc, live[index pc]? = some true ↔ PathFrom roots (children next) pc) ∧ Admitted index next live
  | .error pc => PathFrom roots (children next) pc ∧ (size ≤ index pc ∨ next pc = none)

private theorem frontier_spec (inj : ∀ x y, index x = index y → x = y)
    (s : Frontier index roots (children next) live pending) (ok : Admitted index next live) :
    Spec index roots live.size next (visitIndexed index next live pending) := by
  fun_induction visitIndexed index next live pending with
  | case1 => rw [visitIndexed]; exact ⟨rfl,s.done,ok⟩
  | case2 _ _ _ bound hit ih =>
    rw [visitIndexed,dif_pos bound,if_pos hit]
    exact ih (s.skip (by simp [bound,hit])) ok
  | case3 _ _ _ bound fresh rejected =>
    rw [visitIndexed,dif_pos bound,if_neg fresh,rejected]
    exact ⟨s.path _ (.inr List.mem_cons_self),.inr rejected⟩
  | case4 live pc rest bound fresh cs found ih =>
    rw [visitIndexed,dif_pos bound,if_neg fresh,found]
    have step := s.visit inj bound
    simp only [children,found,Option.getD_some] at step
    have allowed : Admitted index next (live.set (index pc) true) := by
      intro x hit
      rcases (marked_set inj bound _).mp hit with rfl | old
      · simp [found]
      · exact ok _ old
    simpa using ih step allowed
  | case5 _ _ _ beyond =>
    rw [visitIndexed,dif_neg beyond]
    exact ⟨s.path _ (.inr List.mem_cons_self),.inl (Nat.le_of_not_gt beyond)⟩

private theorem spec (inj : ∀ x y, index x = index y → x = y) :
    Spec index roots size next (visitIndexed index next (Array.replicate size false) roots) := by
  simpa only [Array.size_replicate] using
    frontier_spec inj (Frontier.start (roots:=roots) (size:=size) (succ:=children next))
      (by simp [Admitted,Array.getElem?_replicate])

private theorem transfer {left right : α → List α}
    (same : ∀ x, PathFrom roots right x → left x = right x) (path : PathFrom roots left x) :
    PathFrom roots right x := by
  induction path with
  | root h => exact .root h
  | step _ edge mem ih =>
    cases Except.ok.inj edge
    exact .step ih rfl (by rw [same _ ih] at mem; exact mem)

/-- A refusing traversal accepts exactly when every state on the unrestricted
    graph passes the test. Only accepted states need to fit in the mask. -/
theorem allIndexed_iff {accepts : α → Bool} (inj : ∀ x y, index x = index y → x = y)
    (bound : ∀ x, accepts x → index x < size) :
    allIndexed size index roots succ accepts ↔ ∀ x, PathFrom roots succ x → accepts x := by
  let next x := if accepts x then some (succ x) else none
  let run := visitIndexed index next (Array.replicate size false) roots
  change run.isOk ↔ _
  have same x (good : accepts x) : children next x = succ x := by simp [children,next,good]
  have result : Spec index roots size next run := spec inj
  cases ran : run with
  | ok live =>
    rw [ran] at result
    obtain ⟨_,marked,permitted⟩ := result
    have allowed x (h : PathFrom roots (children next) x) : accepts x := by
      simpa [next] using permitted x ((marked x).mpr h)
    exact ⟨fun _ x path => allowed x (transfer (fun y h => (same y (allowed y h)).symm) path),fun _ => rfl⟩
  | error x =>
    rw [ran] at result
    obtain ⟨path,rejected⟩ := result
    refine ⟨by simp [Except.isOk,Except.toBool],fun valid => ?_⟩
    have good := valid x (transfer (fun y h => same y (valid y h)) path)
    rcases rejected with beyond | stopped
    · exact (Nat.not_le.mpr (bound _ good) beyond).elim
    · simp [next,good] at stopped

end Indexed

private theorem walk_spec : Spec id roots size next (visitWith next (Array.replicate size false) roots) :=
  spec (fun _ _ h => h)

theorem visitWith_exact (ran : visitWith next (Array.replicate size false) roots = .ok bits) :
    Exact size (children next) bits roots ∧ Permits next bits := by
  have h := walk_spec (roots:=roots) (size:=size) (next:=next)
  rw [ran] at h
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem visitWith_error (ran : visitWith next (Array.replicate size false) roots = .error pc) :
    PathFrom roots (children next) pc ∧ (size ≤ pc ∨ next pc = none) := by
  simpa only [ran,Spec,id] using walk_spec (roots:=roots) (size:=size) (next:=next)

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
