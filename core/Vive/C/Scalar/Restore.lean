-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.State

/-! Project scoped arithmetic updates back to live worker slots. -/
namespace Vive.C.Scalar
variable {α : Type}

def external (number : Int → α) (old : Option α) (next : Option Cell) :=
  match next.bind Cell.contents with
  | some value => some (number value)
  | none => old

def restore (number : Int → α) (s : Array (Option α)) (st : Store) :=
  s.mapIdx fun i old => external number old (st i)

variable {s : Array (Option α)} {number : Int → α}

theorem restored (read : ∀ i (h : i < s.size), external number s[i] (st i) = s[i]) :
    restore number s st = s := by
  apply Array.ext
  · simp [restore]
  · intro i _ ok
    simp only [restore,Array.getElem_mapIdx]
    exact read i ok

theorem inserted (store : Store) (i : Nat) (t : CType) (n : Int) :
    restore number s (put store i ⟨t,some n,true⟩) = (restore number s store).set! i (some (number n)) := by
  apply Array.ext
  · simp [restore]
  · intro j _ bound
    have h : j < s.size := by simpa [restore] using bound
    by_cases eq : i = j
    · subst i
      simp [restore,put,h,external]
    · have hj : j < (restore number s store).size := by simp [restore,h]
      simp only [Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds hj]
      simp [restore,put,eq]
end Vive.C.Scalar
