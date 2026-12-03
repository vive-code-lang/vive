-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Links
import ViveProofs.Cost.Worklist

/-! Reverse dependencies used to reschedule instructions. A destination
    outside the table contributes no stored entry. -/
namespace ViveProofs.Cost.Links

open Vive.Analysis (Links)
open Vive.Analysis.Links
open Worklist (total weight)

@[simp] theorem neighbors_eq (ps : Links) (i : Nat) (hi : i < ps.size) : ps.neighbors i = ps[i] := by
  simp [neighbors,hi]

theorem neighbors_invalid (ps : Links) (i : Nat) (hi : ¬i < ps.size) : ps.neighbors i = [] := by
  simp [neighbors,getElem?_neg ps i hi]

def edges (ps : Links) := total ps.size fun i => (ps.neighbors i).length

private abbrev put (src : Nat) (ps : Links) (dst : Nat) : Links := ps.modify dst (src :: ·)

private theorem put_at (ps : Links) (src dst i : Nat) (hi : i < ps.size) :
    (put src ps dst).neighbors i = if dst = i then src :: ps.neighbors i else ps.neighbors i := by
  simp only [neighbors_eq ps i hi,neighbors_eq (put src ps dst) i (by simpa using hi),Array.getElem_modify]

private theorem price (ps : Links) (src dst : Nat) : edges (put src ps dst) ≤ edges ps + 1 := by
  have other (j) (hj : j < ps.size) (diff : j ≠ dst) :
      ((put src ps dst).neighbors j).length = (ps.neighbors j).length := by
    rw [put_at _ _ _ _ hj,if_neg (Ne.symm diff)]
  simp only [edges,Array.size_modify]
  by_cases valid : dst < ps.size
  · have eq := Worklist.total_cell (f := fun j => ((put src ps dst).neighbors j).length)
      (g := fun j => (ps.neighbors j).length) valid other
    dsimp only at eq
    rw [put_at _ _ _ _ valid,if_pos rfl,List.length_cons] at eq
    omega
  rw [Worklist.total_congr (fun j hj => other j hj (by omega))]
  omega

private theorem add (ps : Links) (src : Nat) (xs : List Nat) :
    let out := xs.foldl (put src) ps
    out.size = ps.size ∧ edges out ≤ edges ps + xs.length ∧
    ∀ j < ps.size, ∀ k, k ∈ out.neighbors j ↔ k ∈ ps.neighbors j ∨ (k = src ∧ j ∈ xs) := by
  induction xs generalizing ps with
  | nil => simp
  | cons dst xs ih =>
    obtain ⟨size,cost,mem⟩ := ih (put src ps dst)
    have p := price ps src dst
    simp only [List.foldl_cons,List.length_cons]
    refine ⟨by simpa using size,by omega,?_⟩
    intro j hj k
    rw [mem j (by simpa using hj),put_at _ _ _ _ hj]
    by_cases hit : dst = j
    · by_cases here : k = src <;> simp [hit,here]
    simp [hit,Ne.symm hit]

private abbrev insert (f : Nat → List Nat) (ps : Links) (i : Nat) := (f i).foldl (put i) ps

private theorem collect (ps : Links) (f : Nat → List Nat) (xs : List Nat) :
    let out := xs.foldl (insert f) ps
    out.size = ps.size ∧ edges out ≤ edges ps + weight (fun i => (f i).length) xs ∧
    ∀ j < ps.size, ∀ k, k ∈ out.neighbors j ↔ k ∈ ps.neighbors j ∨ (k ∈ xs ∧ j ∈ f k) := by
  induction xs generalizing ps with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨size,cost,mem⟩ := ih (insert f ps i)
    obtain ⟨grow,p,added⟩ := add ps i (f i)
    change edges (insert f ps i) ≤ _ at p
    simp only [List.foldl_cons,Worklist.weight_cons]
    refine ⟨size.trans grow,by omega,?_⟩
    intro j hj k
    rw [mem j (grow.symm ▸ hj),added j hj]
    by_cases hit : k = i <;> by_cases read : j ∈ f i <;> simp [hit,read,or_assoc]

private theorem transpose_eq (n : Nat) (f : Nat → List Nat) :
    transpose n f = (List.range n).foldl (insert f) (Array.replicate n []) := by
  simp [transpose,Id.run,Std.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,←List.range_eq_range']

theorem transpose_spec (n : Nat) (f : Nat → List Nat) :
    (transpose n f).size = n ∧ edges (transpose n f) ≤ total n (fun i => (f i).length) ∧
    ∀ j k, k ∈ (transpose n f).neighbors j ↔ j < n ∧ k < n ∧ j ∈ f k := by
  obtain ⟨size,cost,mem⟩ := collect (Array.replicate n []) f (List.range n)
  simp only [←transpose_eq,Array.size_replicate] at size cost mem
  have free : edges (Array.replicate n []) = 0 := by
    simp only [edges,Array.size_replicate]
    rw [Worklist.total_congr (g := fun _ => 0) (by intro i hi; simp [hi])]
    simp
  refine ⟨size,by simpa [free,total] using cost,?_⟩
  intro j k
  by_cases valid : j < n
  · simpa [valid] using mem j valid k
  rw [neighbors_invalid _ _ (by omega)]
  simp [valid]

end ViveProofs.Cost.Links
