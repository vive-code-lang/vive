-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Model

/-! An empty backing of any legal width denotes the empty map. Its count
    is zero and its concrete mask matches the size. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table

def blank (n : Nat) (K : Type := UInt64) : Table K := ⟨Array.replicate n none⟩

@[simp] theorem blank_width (n) : (blank n K).width = n := by simp [blank,width]

@[simp] theorem blank_at (n i) : (blank n K).at? i = none := by
  simp [blank,at?,Array.getElem?_replicate]

@[simp] theorem blank_entries (n) : (blank n K).entries = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp [member]

@[simp] theorem blank_len (n) : (blank n K).len = 0 := by simp [len]

@[simp] theorem blank_get [DecidableEq K] (n k) : (blank n K).get k = none := by simp [get]

@[simp] theorem blank_backing [KeyForm K] (n) (fields : Pair K → List Value) :
    (blank n K).backing fields = .indexed 0 (Array.replicate n none) := by
  simp only [backing,blank_len]
  simp [records,blank]

@[simp] theorem blank_storage [KeyForm K] (n) (read : Pair K → Value := wordValue) :
    (blank n K).storage read = .indexed 0 (Array.replicate n none) :=
  blank_backing n (binding read)

theorem blank_valid [KeyForm K] (layout : Layout n) : (blank n K).Valid := by
  refine ⟨by simpa,by simp,?_,?_⟩
  · simp [Unique]
  · simp [Reachable]

theorem blank_of_zero (t : Table K) (empty : t.len = 0) : t = blank t.width K := by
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
