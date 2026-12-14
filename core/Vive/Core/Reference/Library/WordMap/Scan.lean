-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Edit
import Vive.Core.IndexedBuffer

/-! A forward scan of sparse storage tracks the empty prefix. The
    count guarantees the scan finds a resident whenever work remains. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t : Table K}

def EmptyBefore (t : Table K) (pos : Nat) := ∀ i < pos, t.at? i = none

theorem empty_all (h : t.EmptyBefore t.width) : t.len = 0 := by
  have nil : t.entries = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨i,e⟩ := (member ..).mp hx
    rw [h i (inside e)] at e
    contradiction
  simp [len,nil]

def first [KeyForm K] (t : Table K) (start : Nat) := IndexedBuffer.findOccupied t.buckets start t.width

theorem advance (h : t.EmptyBefore i) (here : i < t.width) : (t.put i none).EmptyBefore (i+1) := by
  intro j lt
  by_cases same : i = j
  · subst j
    exact put_hit here
  · rw [put_ne same]
    exact h j (by omega)

theorem found [KeyForm K] {start : Nat} (h : t.EmptyBefore start) (live : 0 < t.len) :
    ∃ x, t.at? (t.first start) = some x ∧ start ≤ t.first start ∧ t.EmptyBefore (t.first start) := by
  have result := IndexedBuffer.findOccupied_spec t.buckets start t.width
  change (t.first start = t.width ∨ _) ∧ _ at result
  simp only [buckets_size,Nat.min_self,buckets_at,Option.isSome_map'] at result
  have rest (j : Nat) (before : j < t.first start) (inside : j < t.width) : t.at? j = none := by
    by_cases old : j < start
    · exact h j old
    have vacant := result.2 j (show start ≤ j by omega) (Nat.lt_min.mpr ⟨before,inside⟩)
    simpa using vacant
  rcases result.1 with end_ | ⟨lo,hi,hit⟩
  · have nil := empty_all (t := t) (fun j lt => rest j (by omega) lt)
    omega
  · obtain ⟨x,p⟩ := Option.isSome_iff_exists.mp hit
    change t.first start < t.width at hi
    exact ⟨x,p,lo,fun j lt => rest j lt (by omega)⟩

end Table

end Vive.Core.Reference.Library.WordMap
