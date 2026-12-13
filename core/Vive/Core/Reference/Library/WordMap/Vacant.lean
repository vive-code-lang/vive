-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Model

/-! An empty backing of any legal width denotes the empty map. Its count
    is zero and its concrete mask matches the size. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table

def blank (n : Nat) : Table := ⟨Array.replicate n none⟩

@[simp] theorem blank_width (n) : (blank n).width = n := by simp [blank,width]

@[simp] theorem blank_at (n i) : (blank n).at? i = none := by
  simp [blank,at?,Array.getElem?_replicate]

@[simp] theorem blank_entries (n) : (blank n).entries = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp [member]

@[simp] theorem blank_len (n) : (blank n).len = 0 := by simp [len]

@[simp] theorem blank_get (n k) : (blank n).get k = none := by simp [get]

@[simp] theorem blank_storage (n) (read : Pair → Value := wordValue) :
    (blank n).storage read = .indexed 0 (Array.replicate n none) := by
  simp only [storage,blank_len]
  simp [buckets,blank]

theorem blank_valid (layout : Layout n) : (blank n).Valid := by
  refine ⟨by simpa,by simp,?_,?_⟩
  · simp [Unique]
  · simp [Reachable]

theorem blank_of_zero (t : Table) (empty : t.len = 0) : t = blank t.width := by
  have all : ∀ i, t.at? i = none := by
    have nil : t.entries = [] := List.length_eq_zero_iff.mp empty
    intro i
    cases h : t.at? i with
    | none => rfl
    | some x =>
      have mem := (t.member x).mpr ⟨i,h⟩
      simp [nil] at mem
  cases t with
  | mk cells =>
    change Table.mk cells = Table.mk (Array.replicate cells.size none)
    congr 1
    apply Array.ext (by simp)
    intro i h h'
    have e := all i
    simpa [at?,getElem?_pos cells i h] using e

end Table

end Vive.Core.Reference.Library.WordMap
