-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive

/-! Sparse storage is determined by the capacity, occupied count
    and the word, if any, at each physical position. Values beyond
    the capacity have no physical representation. -/
namespace Vive.Core.Reference.Library.WordDeque

structure Image where
  cap : Nat
  count : Nat
  cell : Nat → Option UInt64

namespace Image

def cells (s : Image) := Array.ofFn fun i : Fin s.cap => (s.cell i).map Value.word
def storage (s : Image) := Value.indexed s.count s.cells
def empty (n : Nat) : Image := ⟨n,0,fun _ => none⟩

@[simp] theorem size (s : Image) : s.cells.size = s.cap := Array.size_ofFn
theorem atIndex (s : Image) (i : Nat) (h : i < s.cap) :
    s.cells[i]'(by simpa) = (s.cell i).map Value.word := by simp [cells]

theorem read (s : Image) (i : Nat) (h : i < s.cap) :
    s.cells[i]? = some ((s.cell i).map Value.word) := by
  rw [getElem?_pos s.cells _ (by simpa),s.atIndex _ h]

theorem empty_cells (n : Nat) : (empty n).cells = Array.replicate n none := by
  apply Array.ext
  · simp [empty]
  · intro i a b; simp [empty,cells]

theorem congr_cells {s t : Image} (size_ : s.cap = t.cap) (same : ∀ i < s.cap, s.cell i = t.cell i) :
    s.cells = t.cells := by
  apply Array.ext
  · simp [size_]
  · intro i a b
    have ha : i < s.cap := by simpa using a
    have hb : i < t.cap := by simpa using b
    rw [atIndex s i ha,atIndex t i hb,same i ha]

theorem congr_storage {s t : Image} (size_ : s.cap = t.cap) (count_ : s.count = t.count)
    (same : ∀ i < s.cap, s.cell i = t.cell i) : s.storage = t.storage := by
  rw [storage,storage,count_,congr_cells size_ same]

theorem release (s : Image) (m : Memory) :
    Reference.release s.storage m = {m with held := m.held-s.cap} := by
  have live (i : Nat) (h : i < s.cells.size) : ∃ w : Option UInt64, s.cells[i] = w.map Value.word :=
    ⟨s.cell i,s.atIndex i (by simpa using h)⟩
  have words : ∀ v ∈ s.cells.toList, ∃ w : Option UInt64, v = w.map Value.word := by
    intro v h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    rw [←e]
    exact live i hi
  have vanish (xs : List (Option Value)) (mem : Memory)
      (h : ∀ v ∈ xs, ∃ w : Option UInt64, v = w.map Value.word) :
      xs.foldr (fun x m => match _selected : x with | none => m | some v => Reference.release v m) mem = mem := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨w,rfl⟩ := h x List.mem_cons_self
      rw [List.foldr_cons,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      cases w <;> simp [Reference.release]
  rw [storage,Reference.release,←Array.foldr_toList,size]
  exact vanish _ _ words
end Image

end Vive.Core.Reference.Library.WordDeque
