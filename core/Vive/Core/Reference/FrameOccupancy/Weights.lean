-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

namespace Vive.Core.Reference

/-- Account for each occurrence, including repeated values. -/
def weight (cost : α → Nat) (items : List α) := (items.map cost).sum

namespace weight

@[simp] theorem nil (f : α → Nat) : weight f [] = 0 := rfl

@[simp] theorem cons (f : α → Nat) (x : α) (xs : List α) :
    weight f (x::xs) = f x + weight f xs := by simp [weight]

@[simp] theorem append (f : α → Nat) (xs ys : List α) :
    weight f (xs ++ ys) = weight f xs + weight f ys := by induction xs <;> simp_all [Nat.add_assoc]

theorem perm (f : α → Nat) (swap : xs.Perm ys) : weight f xs = weight f ys := by
  induction swap <;> simp_all [Nat.add_left_comm]

theorem zero (xs : List α) (h : ∀ x ∈ xs, f x = 0) : weight f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cons,h x (.head _),ih (fun y e => h y (.tail _ e))]

theorem replace (f : α → Nat) {xs : List α} {i : Nat} (old : xs[i]? = some x) (y : α) :
    weight f (xs.set i y) + f x = weight f xs + f y := by
  induction xs generalizing i with
  | nil => simp at old
  | cons h t ih =>
    cases i
    · cases old; simp; omega
    · simp only [List.getElem?_cons_succ] at old
      have tail := ih old
      simp only [List.set_cons_succ,cons]
      omega

theorem set (f : α → Nat) {xs : Array α} {i : Nat} (old : xs[i]? = some x) (y : α) :
    weight f (xs.set! i y).toList + f x = weight f xs.toList + f y := by
  simpa [Array.set!_eq_setIfInBounds] using replace f (xs := xs.toList) (by simpa using old) y

end weight

def occupiedCells (xs : Array (Option α)) := weight (fun v => if v.isSome then 1 else 0) xs.toList

namespace occupiedCells

theorem init (n : Nat) : occupiedCells (Array.replicate n (none : Option α)) = 0 := by
  apply weight.zero
  simp

theorem empty {xs : Array (Option α)} (h : occupiedCells xs = 0) : ∀ x ∈ xs, x = none := by
  intro x hit
  obtain ⟨as,bs,eq⟩ := List.mem_iff_append.mp (Array.mem_toList.mpr hit)
  unfold occupiedCells at h
  rw [eq,weight.append,weight.cons] at h
  cases x <;> simp_all

theorem vacant {xs : Array (Option α)} (place : xs[i]? = some none) (v : α) :
    occupiedCells (xs.set! i (some v)) = occupiedCells xs + 1 := by
  simpa [occupiedCells] using weight.set (fun x => if x.isSome then 1 else 0) place (some v)

theorem full {xs : Array (Option α)} {i : Nat} (place : xs[i]?.join = some v) :
    xs[i]? = some (some v) := by
  cases atI : xs[i]? <;> simp_all

theorem removed {xs : Array (Option α)} (place : xs[i]?.join = some v) :
    occupiedCells (xs.set! i none) + 1 = occupiedCells xs := by
  simpa [occupiedCells] using weight.set (fun x => if x.isSome then 1 else 0) (full place) none

theorem changed {xs : Array (Option α)} (place : xs[i]?.join = some v) (w : α) :
    occupiedCells (xs.set! i (some w)) = occupiedCells xs := by
  simpa [occupiedCells] using weight.set (fun x => if x.isSome then 1 else 0) (full place) (some w)

theorem leaving {i j : Nat} {xs : Array (Option α)} (place : xs[i]?.join = some v) (free : xs[j]? = some none) :
    (xs.set! i none)[j]? = some none := by
  have apart : i ≠ j := by rintro rfl; simp [free] at place
  simpa [Array.set!_eq_setIfInBounds,apart] using free

end occupiedCells
end Vive.Core.Reference
