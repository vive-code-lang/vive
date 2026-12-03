-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body
import Vive.Core.IndexedBuffer.Operations

/-! Logical values in a sparse backing appear in physical
    index order. A cleared prefix has no residents. Releasing
    the remaining values in order defines the memory result. -/
namespace Vive.Core.Reference.Library.Sparse

abbrev Row := List (Option Value)
def items (xs : Row) := xs.filterMap id
def count (xs : Row) := (items xs).length
def pad (i : Nat) (xs : Row) : Row := List.replicate i none ++ xs
def cells (i : Nat) (xs : Row) := (pad i xs).toArray
def entry (i : Nat) (xs : Row) := Value.indexed (count xs) (cells i xs)
def blank (n : Nat) := Value.indexed 0 (Array.replicate n none)
def dispose (xs : Row) (m : Memory) := (items xs).foldl (fun mem x => release x mem) m
def slot (s : Value) := #[some s]
def cost (xs : Row) := 7*count xs+5
theorem width (xs : Row) : count xs ≤ xs.length := List.length_filterMap_le ..
@[simp] theorem length (i : Nat) (xs : Row) : (pad i xs).length=i+xs.length := by simp [pad]
@[simp] theorem size (i : Nat) (xs : Row) : (cells i xs).size=i+xs.length := by simp [cells]
@[simp] theorem more (i j : Nat) (xs : Row) : pad i (pad j xs)=pad (i+j) xs := by
  simp only [pad,List.replicate_append_replicate,←List.append_assoc]
@[simp] theorem padded (i : Nat) (xs : Row) : items (pad i xs)=items xs := by simp [items,pad]
@[simp] theorem occupied (v : Value) (xs : Row) : items (some v::xs)=v::items xs := rfl
@[simp] theorem expose (xs : Row) : count xs=0 → xs=List.replicate xs.length none := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    cases x
    · intro h
      have e := ih h
      rw [List.length_cons,List.replicate_succ]; exact congrArg (List.cons none) e
    · intro h; cases h
theorem done (z : count xs=0) (i) : entry i xs=blank (i+xs.length) := by
  unfold entry; rw [z]
  unfold blank cells pad
  have c := congrArg (fun ys => List.replicate i none ++ ys) (expose xs z)
  dsimp only at c; rw [c,List.replicate_append_replicate,List.toArray_replicate]
theorem found (nz : count xs>0) : ∃ k v ys, xs=pad k (some v::ys) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases a
    · obtain ⟨k,v,ys,e⟩ := ih nz
      exact ⟨k+1,v,ys,by simp [e,pad,List.replicate_succ]⟩
    · exact ⟨0,_,xs,rfl⟩

theorem inspect (i k : Nat) (v : Value) (xs : Row) :
    (cells i (pad k (some v::xs)))[i+k]? = some (some v) := by
  rw [cells,more]; simp [pad,List.getElem?_append]
theorem before (i k : Nat) (xs : Row) (lt : j<i+k) : (cells i (pad k xs))[j]?=some none := by
  rw [cells,more,pad]; simp [List.getElem?_append,lt]
theorem first (i k : Nat) (v : Value) (ys : Row) :
    let xs := pad k (some v::ys)
    IndexedBuffer.findOccupied (cells i xs) i (i+xs.length) = i+k := by
  let xs := pad k (some v::ys)
  let t := cells i xs
  let n := i+xs.length
  let p := IndexedBuffer.findOccupied t i n
  have room : i+k<n := by simp [n,xs]
  have w : t.size=n := size ..
  have read : t[i+k]?=some (some v) := inspect ..
  have h := IndexedBuffer.findOccupied_spec t i n
  change (p=n ∨ i≤p ∧ p < min n t.size ∧ t[p]?.join.isSome) ∧ _ at h
  have le : p ≤ i+k := by
    by_cases past : i+k<p
    · have blank := h.2 (i+k) (by omega) (Nat.lt_min.mpr ⟨past,by omega⟩)
      rw [read] at blank; contradiction
    · omega
  change p=i+k
  by_cases done : p=i+k
  · exact done
  have no : t[p]?=some none := before i k _ (by omega)
  rcases h.1 with g | ⟨_,_,ok⟩
  · omega
  · rw [no] at ok; contradiction

theorem clear (i k : Nat) (v : Value) (ys : Row) :
    (cells i (pad k (some v::ys))).set! (i+k) none = cells (i+k+1) ys := by
  rw [cells,more]
  have cells_ : pad (i+k+1) ys=pad (i+k) (none::ys) := by rw [←more]; rfl
  unfold cells; rw [cells_]
  apply Array.toList_inj.mp
  simp only [Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,List.toList_toArray]
  simp [pad,List.set_append]

end Vive.Core.Reference.Library.Sparse
