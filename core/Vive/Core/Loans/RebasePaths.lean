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

end Vive.Core.WindowOrigins
