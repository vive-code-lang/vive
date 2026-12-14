-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Packet

namespace Vive.Core.Reference.Library.PackedKey

namespace BytesMatch
structure Input where
  k : Key
  r : Query
  size : k.sized

namespace Input
variable (x : Input)
def same := ContentKey.same x.k x.r.key
def value : UInt64 := if x.same then 1 else 0
def fits := x.k.size=x.r.len.toUInt64
def agrees (i : Nat) := ∀ j<i,x.k.data.cells[j]?=some (x.r.packet j)

theorem width (a : x.fits) : x.k.data.cells.size=x.r.width := by
  rw [x.size,a,UInt64.toNat_ofNat_of_lt' x.r.sized];rfl
theorem initial : x.agrees 0 := by intro _ h;omega
theorem more (a : x.agrees i) (e : x.k.data.cells[i]?=some (x.r.packet i)) : x.agrees (i+1) := by
  intro j inside
  by_cases h : j=i
  · subst j;exact e
  · exact a j (by omega)

theorem exactMatch : x.same ↔ x.fits ∧ x.agrees x.r.width := by
  change decide (x.k.size :: x.k.data.cells.toList = x.r.len.toUInt64 :: x.r.words.toArray.toList) = true ↔ _
  simp only [decide_eq_true_eq,List.cons.injEq,List.toList_toArray]
  constructor
  · rintro ⟨size,data⟩
    refine ⟨size,fun j inside => ?_⟩
    have h : x.k.data.cells.toList[j]?=some (x.r.packet j) := by rw [data,x.r.get inside]
    simpa using h
  · rintro ⟨size,agree⟩
    refine ⟨size,List.ext_getElem? (fun i => ?_)⟩
    by_cases h : i<x.r.width
    · rw [x.r.get h];simpa using agree i h
    · have op : x.k.data.cells.toList.length≤i := by simp [x.width size,Nat.le_of_not_gt h]
      have oq : x.r.words.length≤i := by rw [x.r.count];exact Nat.le_of_not_gt h
      rw [List.getElem?_eq_none op,List.getElem?_eq_none oq]

theorem hit (a : x.fits) (b : x.agrees x.r.width) : x.value=1 := by
  unfold value;exact if_pos (x.exactMatch.mpr ⟨a,b⟩)
theorem different (a : ¬x.fits) : x.value=0 := by
  unfold value;exact if_neg (fun e => a (x.exactMatch.mp e).1)
theorem mismatch (h : i<x.r.width) (e : x.k.data.cells[i]?=some v) (no : v≠x.r.packet i) : x.value=0 := by
  unfold value;apply if_neg;intro h'
  exact no (Option.some.inj (e.symm.trans ((x.exactMatch.mp h').2 i h)))

end Input
end BytesMatch
end Vive.Core.Reference.Library.PackedKey
