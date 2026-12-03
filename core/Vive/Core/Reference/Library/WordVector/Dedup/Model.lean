-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer
import Vive.Core.Reference.Library.WordVector.Mutate

/-! The public effect is Lean’s List.eraseReps, which preserves the
    first word of each run of adjacent equals. The optimized provider
    starts moving words only at the first equal pair. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dedup
open Adapter

abbrev Words := List UInt64

def first : Words → Option Nat
  | a::b::xs => if a = b then some 0 else (first (b::xs)).map (·+1)
  | _ => none

def squeeze : Words → Words
  | a::b::xs => if a = b then squeeze (b::xs) else a::squeeze (b::xs)
  | xs => xs

private theorem loop_eq (x : UInt64) (xs acc : Words) :
    List.eraseReps.loop x xs acc = acc.reverse ++ squeeze (x::xs) := by
  induction xs generalizing x acc with
  | nil => simp [List.eraseReps.loop,squeeze]
  | cons y ys ih =>
    by_cases same : x = y
    · subst y; simp [List.eraseReps.loop,ih,squeeze]
    · have no : (x == y) = false := by simp [same]
      simp [List.eraseReps.loop,no,same,ih,squeeze]

theorem spec_eq (xs : Words) : squeeze xs = xs.eraseReps := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa [List.eraseReps] using (loop_eq x xs []).symm

theorem bound (xs : Words) : (squeeze xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons y ys => rw [squeeze]; split <;> simp_all <;> omega

theorem unique (xs : Words) (h : first xs = none) : squeeze xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      by_cases e : x = y
      · simp [first,e] at h
      · have none_ : first (y::ys) = none := by simpa [first,e] using h
        simp [squeeze,e,ih none_]

theorem cut (xs : Words) (h : first xs = some i) :
    i+1 < xs.length ∧ squeeze xs = xs.take i ++ squeeze (xs.drop i) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      by_cases e : x = y
      · have : i = 0 := by simpa [first,e] using h.symm
        simp [this]
      · rw [first,if_neg e] at h
        cases k : first (y::ys) with
        | none => simp [k] at h
        | some j =>
          have eq : i = j+1 := by simpa [k] using h.symm
          subst i
          obtain ⟨b,rest⟩ := ih k
          constructor
          · simp only [List.length_cons] at *; omega
          · rw [squeeze,if_neg e,rest]; rfl

def find (v : Buffer) := first v.items.toList
def result (v : Buffer) := {v with items := (squeeze v.items.toList).toArray}

theorem contents (v : Buffer) : (result v).items.toList = v.items.toList.eraseReps := spec_eq _
theorem valid (v : Buffer) (h : v.Valid) : (result v).Valid :=
  ⟨Nat.le_trans (bound _) h.bound,h.fits⟩

theorem intact (v : Buffer) (h : find v = none) : result v = v := by
  simp [result,unique _ h]

theorem partition (v : Buffer) (h : find v = some i) :
    i < v.len ∧ (v.front i).extend (squeeze (v.tail i)) = result v := by
  obtain ⟨lt,same⟩ := cut _ h
  exact ⟨Nat.lt_of_succ_lt lt,by simp [result,same,Buffer.extend,Buffer.front,Buffer.tail]⟩

def spec (r : Request) := r.call .zero (some (result r.vec)) true 0 r.mem r.vec.len
abbrev Certificate (p : Checked) (proc : CheckedProc) := Mutation .zero spec p proc

end Dedup

end Vive.Core.Reference.Library.WordVector
