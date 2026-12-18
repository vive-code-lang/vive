-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Loans.Rebase

/-! Each resulting parent is the endpoint of a finite path through
    retiring descriptors. Membership is exact even on cyclic joins. -/
namespace Vive.Core.WindowOrigins
open Vive.Analysis

variable {f a b : Frame}

theorem finite (f : Frame) (ends roots : List Nat) : ∃ xs, Reachable.reachableFromRoots roots (walk f ends) = .ok xs := by
  apply Reachable.admits_iff_finite_solution.mpr
  refine ⟨roots ++ ends.flatMap (parents f),fun _ m => List.mem_append_left _ m,?_⟩
  intro x _
  refine ⟨children f ends x,rfl,?_⟩
  intro y m
  unfold children at m
  split at m <;> try contradiction
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨x,List.contains_iff_mem.mp (by assumption),m⟩

abbrev Reach (f : Frame) (ends : List Nat) (i j : Nat) := Reachable.Reach (parents f i) (walk f ends) j
def Endpoint (f : Frame) (ends : List Nat) (i j : Nat) := Reach f ends i j ∧ j ∉ ends

private theorem part (ends xs init : List Nat) :
    xs.foldl (keep ends) init = (xs.filter (!ends.contains ·)).reverse ++ init := by
  induction xs generalizing init with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons,ih]
    by_cases hit : j ∈ ends <;> simp [keep,hit,List.filter_cons]

private theorem search (f : Frame) (ends : List Nat) (i : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧ (∀ j, j ∈ xs ↔ Endpoint f ends i j) ∧ sources f ends i = xs.mergeSort := by
  obtain ⟨visited,run⟩ := finite f ends (parents f i)
  obtain ⟨distinct,reach,_⟩ := Reachable.reachableFromRoots_exact run
  obtain ⟨done,read,_,eq⟩ := Reachable.foldFromRoots_of_order (inspect:=id) (getCalls:=walk f ends)
    (add:=keep ends) (start:=[]) run
  refine ⟨(visited.filter (!ends.contains ·)).reverse,?_,?_,?_⟩
  · exact (List.reverse_perm _).nodup_iff.mpr (List.filter_sublist.nodup distinct)
  · simp [Endpoint,Reach,reach]
  simp [sources,read,eq,part]

theorem source_iff : j ∈ sources f ends i ↔ Endpoint f ends i j := by
  obtain ⟨xs,_,member,eq⟩ := search f ends i
  simpa [eq] using member j

theorem external (held : j ∈ parents f i) (outside : j ∉ ends) : j ∈ sources f ends i :=
  source_iff.mpr ⟨.root held,outside⟩

theorem arranged : (sources f ends i).Pairwise (· ≤ ·) ∧ (sources f ends i).Nodup := by
  obtain ⟨xs,nodup,_,eq⟩ := search f ends i
  rw [eq]
  constructor
  · simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) xs
  exact (List.mergeSort_perm _ _).nodup_iff.mpr nodup

def Bounded (f : Frame) := ∀ i j, j ∈ parents f i → j < f.size

theorem Bounded.reached (ok : Bounded f) (path : Reach f ends i j) : j < f.size := by
  induction path with
  | root mem => exact ok _ _ mem
  | step prior hit mem ih =>
    cases Except.ok.inj hit
    unfold children at mem
    split at mem <;> first | exact ok _ _ mem | contradiction

theorem Bounded.sources (ok : Bounded f) (mem : j ∈ sources f ends i) : j < f.size :=
  ok.reached (source_iff.mp mem).1

structure Widens (a b : Frame) : Prop where
  sub : ∀ i, parents a i ⊆ parents b i

theorem Widens.reach (h : Widens a b) (v : Reach a ends i j) : Reach b ends i j := by
  induction v with
  | root m => exact .root (h.sub _ m)
  | step _ got next ih =>
    cases Except.ok.inj got
    apply ih.step rfl
    unfold children at next ⊢
    split at next <;> try contradiction
    rw [if_pos (by assumption)]
    exact h.sub _ next

theorem Widens.endpoint (h : Widens a b) (v : Endpoint a ends i j) : Endpoint b ends i j := by
  exact ⟨h.reach v.1,v.2⟩

theorem Widens.sources (h : Widens a b) : sources a ends i ⊆ sources b ends i := fun _ mem =>
  source_iff.mpr (h.endpoint (source_iff.mp mem))

theorem image_size (v : Edit f) : (image v).size = f.size := (v.getD ⟨f,rfl⟩).property

/-- Selection always consults the original frame. Even repeated names
    therefore contribute the same edit. -/
private theorem fold_at (xs : List Nat) (select : Nat → SlotState) (prior : Edit f) (i : Nat) :
    (image (xs.foldl (rebase f ends select) prior))[i]? =
      if i ∈ xs ∧ active f ends i then some (select i) else (image prior)[i]? := by
  induction xs generalizing prior with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons]
    by_cases later : i ∈ xs ∧ active f ends i
    · simp [later.1,later.2]
    simp only [if_neg later]
    by_cases on : active f ends j
    · simp only [rebase,on,↓reduceIte,image,Option.getD_some,Array.set!_eq_setIfInBounds]
      by_cases eq : i = j
      · subst j
        have valid : i < f.size := by
          by_cases bad : i < f.size
          · exact bad
          have rd := (active_iff.mp on).1
          rw [getElem?_neg f i bad] at rd
          contradiction
        simp [on,valid,(prior.getD ⟨f,rfl⟩).property]
      simp [eq,Ne.symm eq,later]
    by_cases eq : i = j <;> simp [rebase,on,eq,later]

theorem sweep_at (f : Frame) (ends xs : List Nat) (select : Nat → SlotState) (i : Nat) :
    (image (sweep ends (fun _ => xs) (rebase f ends select)))[i]? =
      if i ∈ xs ∧ active f ends i then some (select i) else f[i]? := by
  unfold sweep
  split
  · rename_i nil
    simp [List.isEmpty_iff.mp nil,active,image]
  exact fold_at xs select none i

private theorem marked (xs : List Nat) (ed : Edit f) :
    (xs.foldl (rebase f ends select) ed).isSome = (xs.any (active f ends) || ed.isSome) := by
  induction xs generalizing ed with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih]
    by_cases on : active f ends j <;> simp [rebase,on]

theorem sweep_writes (member : i ∈ xs) (on : active f ends i) (select : Nat → SlotState) (value : select i = v) :
    ∃ s, sweep ends (fun _ => xs) (rebase f ends select) = some s ∧ s.val[i]! = v := by
  subst v
  have present : (sweep ends (fun _ => xs) (rebase f ends select)).isSome := by
    unfold sweep
    split
    · rename_i nil
      simp [active,List.isEmpty_iff.mp nil] at on
    rw [marked,List.any_eq_true.mpr ⟨i,member,on⟩]
    rfl
  obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp present
  have eq := sweep_at f ends xs select i
  rw [found,if_pos ⟨member,on⟩] at eq
  change s.val[i]? = some (select i) at eq
  exact ⟨s,found,by simp [getElem!_def,eq]⟩

end Vive.Core.WindowOrigins
