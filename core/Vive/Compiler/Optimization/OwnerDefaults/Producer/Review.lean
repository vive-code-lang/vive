-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Walk

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

open Core
variable {g : Checked} {p : Site}

private theorem removed (inside : r.2 ≤ n) : Bounded n (remove r cut) := by
  intro x h
  have ⟨which,lt⟩ := List.mem_filter.mp h
  refine ⟨of_decide_eq_true lt,?_⟩
  rcases List.mem_cons.mp which with rfl|tail
  · exact Nat.le_trans (Nat.min_le_left _ _) inside
  · cases List.mem_singleton.mp tail
    exact inside

private theorem omissions (positive : 0 < n) : Bounded n (omitted n rs) := by
  have go (xs : ZeroRanges) {acc : ZeroRanges} (ok : Bounded n acc) : Bounded n (xs.foldl subtract acc) := by
    induction xs generalizing acc with
    | nil => exact ok
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih
      intro r h
      obtain ⟨y,mem,sub⟩ := List.mem_flatMap.mp h
      exact removed (ok y mem).2 _ sub
  exact go rs (by simpa [Bounded] using positive)

private abbrev Marks := Nat → List Site

private def Backed (marks : Marks) (n : Nat) (x : Segment) :=
  x.2.1 < x.2.2 ∧ x.2.2 ≤ n ∧ ∀ k, Includes x.2 k → x.1 ∈ marks k

/-- Finiteness witness for the interval reader. A nonempty interval's
    first offset identifies a finite set of candidate sites. -/
private noncomputable def catalogue (marks : Marks) (n : Nat) : List Segment := by
  classical
  let candidates := (List.range n).flatMap fun lo => (marks lo).flatMap fun p =>
    (List.range (n+1)).map fun hi => (p,(lo,hi))
  exact candidates.filter (Backed marks n ·)

private theorem listed : x ∈ catalogue marks n ↔ Backed marks n x := by
  classical
  simp only [catalogue,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    rcases x with ⟨p,lo,hi⟩
    obtain ⟨nonempty,inside,active⟩ := h
    have have_ : p ∈ marks lo := active lo ⟨Nat.le_refl _,nonempty⟩
    exact ⟨List.mem_flatMap.mpr ⟨lo,List.mem_range.mpr (Nat.lt_of_lt_of_le nonempty inside),
      List.mem_flatMap.mpr ⟨p,have_,List.mem_map.mpr ⟨hi,List.mem_range.mpr (Nat.lt_succ_of_le inside),rfl⟩⟩⟩,
      nonempty,inside,active⟩

private theorem step {marks : Marks} (all : ∀ k, Closed g n k (· ∈ marks k)) (h : Backed marks n x) :
    ∃ children, edges g n x = .ok children ∧ ∀ y ∈ children, Backed marks n y := by
  rcases x with ⟨p,r⟩
  obtain ⟨nonempty,inside,active⟩ := h
  obtain ⟨a,got,_⟩ := all r.1 p (active r.1 ⟨Nat.le_refl _,nonempty⟩)
  have each (k : Nat) (belongs : Includes r k) : Action.Permits k (· ∈ marks k) a := by
    obtain ⟨b,hit,ok⟩ := all k p (active k belongs)
    cases Option.some.inj (hit.symm.trans got)
    exact ok
  simp only [edges,got]
  cases a with
  | pass next =>
    refine ⟨_,rfl,?_⟩
    intro y mem
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨nonempty,inside,fun i h => each i h q m⟩
  | read i next =>
    have absent : ¬Includes r i := fun h => (each i h).1 rfl
    rw [Action.regions,if_neg absent]
    refine ⟨_,rfl,?_⟩
    intro _ mem
    cases List.mem_singleton.mp mem
    exact ⟨nonempty,inside,fun k h => (each k h).2⟩
  | write i next =>
    refine ⟨_,rfl,?_⟩
    intro y mem
    obtain ⟨r',sub,rfl⟩ := List.mem_map.mp mem
    obtain ⟨lt,limit⟩ := removed inside r' sub
    refine ⟨lt,limit,?_⟩
    intro k hk
    obtain ⟨before,ne⟩ := remove_iff.mp ⟨r',sub,hk⟩
    exact each k before (fun same => ne (by simp [Includes,same]))

/-- The independent interval traversal terminates successfully on
    every plan produced by the sparse write analysis. -/
theorem reviewed_plan (positive : 0 < words) (picked : defaults g.findProc? fuel words p = some ranges) :
    ∃ xs, review g p words ranges = .ok xs := by
  classical
  obtain ⟨bounded,_,protect⟩ := omitted_protected picked
  have per (i : Nat) : ∃ ms : List Site, (i < words ∧ ¬ Covered ranges i → p ∈ ms) ∧ Closed g words i (· ∈ ms) := by
    by_cases missing : i < words ∧ ¬ Covered ranges i
    · obtain ⟨xs,first,closed⟩ := protect _ missing.1 missing.2
      exact ⟨xs,fun _ => first,closed⟩
    · exact ⟨[],fun bad => (missing bad).elim,by simp [Closed]⟩
  let marks := fun i => (per i).choose
  have hit := fun i => (per i).choose_spec
  have valid : ranges.all (fun r => r.1 < r.2 && r.2 ≤ words) = true := by simpa [Bounded] using bounded
  simp only [review,valid,↓reduceIte]
  apply Analysis.Reachable.admits_iff_finite_solution.mpr
  refine ⟨catalogue marks words,?_,?_⟩
  · intro x mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨nonempty,inside⟩ := omissions positive r hr
    exact listed.mpr ⟨nonempty,inside,fun k inc => (hit k).1 (omitted_iff.mp ⟨r,hr,inc⟩)⟩
  · intro x mem
    obtain ⟨cs,run,safe⟩ := step (fun k => (hit k).2) (listed.mp mem)
    exact ⟨cs,run,fun y h => listed.mpr (safe y h)⟩

end Vive.Compiler.Optimization.OwnerDefaults.Producer
