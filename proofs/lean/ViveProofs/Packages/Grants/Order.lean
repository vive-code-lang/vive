-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI

/-! Published authority is a canonical ordering of distinct origin
    strings. Two such lists agree precisely when their sets agree. -/
namespace ViveProofs.Packages.Grants
open Vive.Compiler.Package

private theorem accumulated (s : String) (xs acc : List String) :
    List.eraseReps.loop s xs acc = acc.reverse ++ List.eraseReps.loop s xs [] := by
  induction xs generalizing s acc with
  | nil => simp [List.eraseReps.loop]
  | cons t ts ih =>
    cases eq : s == t <;> simp only [List.eraseReps.loop,eq]
    · rw [ih t (s::acc),ih t [s]]
      simp [List.append_assoc]
    · exact ih _ _

private theorem step (s t : String) (xs : List String) :
    (s::t::xs).eraseReps = if s=t then (t::xs).eraseReps else s::(t::xs).eraseReps := by
  by_cases eq : s=t
  · simp [eq,List.eraseReps,List.eraseReps.loop]
  · simp only [if_neg eq,List.eraseReps,List.eraseReps.loop,beq_eq_false_iff_ne.mpr eq]
    exact accumulated t xs [s]

private theorem kept (xs : List String) : n ∈ xs.eraseReps ↔ n ∈ xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases xs with
    | nil => rfl
    | cons t ts =>
      rw [step]
      by_cases eq : s=t <;> simp [eq,ih]

theorem ordered_mem (xs : List String) : n ∈ orderedGrants xs ↔ n ∈ xs := by
  rw [orderedGrants,kept,List.mem_mergeSort]

def Ordered (xs : List String) := xs.Pairwise (· ≤ ·) ∧ xs.Nodup

private theorem unique (sorted : (xs : List String).Pairwise (· ≤ ·)) : Ordered xs.eraseReps := by
  induction xs with
  | nil => simp [Ordered,List.eraseReps]
  | cons s xs ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    replace ih := ih sorted
    cases xs with
    | nil => simp [Ordered,List.eraseReps,List.eraseReps.loop]
    | cons t ts =>
      rw [step]
      split
      · exact ih
      rename_i ne
      refine ⟨List.pairwise_cons.mpr ⟨fun x m => first x ((kept _).mp m),ih.1⟩,List.nodup_cons.mpr ⟨?_,ih.2⟩⟩
      intro hit
      rcases List.mem_cons.mp ((kept _).mp hit) with same | m
      · exact ne same
      have le := (List.pairwise_cons.mp sorted).1 s m
      exact ne (String.le_antisymm (first t List.mem_cons_self) le)

theorem ordered (xs : List String) : Ordered (orderedGrants xs) := by
  apply unique
  have transitive : ∀ x y z : String, decide (x ≤ y) → decide (y ≤ z) → decide (x ≤ z) := by
    simp only [decide_eq_true_eq]; exact fun _ _ _ => String.le_trans
  have total : ∀ x y : String, decide (x ≤ y) || decide (y ≤ x) := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]; exact String.le_total
  simpa only [decide_eq_true_eq] using List.sorted_mergeSort transitive total xs

private theorem least {s : String} (ord : (s::xs).Pairwise (· ≤ ·)) (m : t ∈ s::xs) : s ≤ t := by
  rcases List.mem_cons.mp m with rfl | m
  · exact String.le_refl _
  · exact (List.pairwise_cons.mp ord).1 _ m

theorem Ordered.equal (left : Ordered xs) (right : Ordered ys) (same : ∀ k, k∈xs ↔ k∈ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simpa using (same y).mpr List.mem_cons_self
  | cons x xs ih =>
    cases ys with
    | nil => simpa using (same x).mp List.mem_cons_self
    | cons y ys =>
      have eq : x=y := String.le_antisymm (least left.1 ((same y).mpr List.mem_cons_self))
        (least right.1 ((same x).mp List.mem_cons_self))
      subst y
      obtain ⟨lp,ln⟩ := left
      obtain ⟨rp,rn⟩ := right
      obtain ⟨lx,ln⟩ := List.nodup_cons.mp ln
      obtain ⟨rx,rn⟩ := List.nodup_cons.mp rn
      congr 1
      refine ih ⟨(List.pairwise_cons.mp lp).2,ln⟩ ⟨(List.pairwise_cons.mp rp).2,rn⟩ ?_
      intro k
      by_cases e : k=x
      · simp [e,lx,rx]
      · simpa [e] using same k

theorem ordered_iff (xs ys : List String) : orderedGrants xs = orderedGrants ys ↔ ∀ k, k ∈ xs ↔ k ∈ ys := by
  constructor
  · intro h k
    rw [←ordered_mem xs,←ordered_mem ys,h]
  · exact fun same => Ordered.equal (ordered xs) (ordered ys) (by simpa only [ordered_mem] using same)

end ViveProofs.Packages.Grants
