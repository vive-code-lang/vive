-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Relation

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Owner

/-- The suffix starting at one actual owner index. -/
def Position (xs : Array UInt64) (i : Nat) (rest : List UInt64) :=
  ∃ before, xs.toList = before ++ rest ∧ before.length = i

theorem Position.start (xs : Array UInt64) : Position xs 0 xs.toList := ⟨[],rfl,rfl⟩

theorem Position.size (h : Position xs i as) : xs.size = i + as.length := by
  obtain ⟨pre,eq,rfl⟩ := h
  rw [←Array.length_toList,eq,List.length_append]

theorem Position.bound (h : Position xs i as) (small : xs.size < UInt64.size) : i < UInt64.size := by
  rw [h.size] at small
  omega

theorem Position.next (h : Position xs i (a::as)) : Position xs (i+1) as := by
  obtain ⟨pre,eq,rfl⟩ := h
  exact ⟨pre++[a],by simpa using eq,by simp⟩

theorem Position.index (h : Position xs i as) : xs.toSubarray[i]? = as.head? := by
  obtain ⟨pre,eq,rfl⟩ := h
  have read : xs[pre.length]? = as.head? := by
    rw [←Array.getElem?_toList,eq,List.getElem?_append_right (by simp)]
    cases as <;> simp
  rw [←read]
  have size : xs.toSubarray.size = xs.size := by simp [Array.toSubarray,Subarray.size]
  by_cases room : pre.length < xs.size
  · rw [getElem?_pos xs.toSubarray pre.length (by rwa [size]),getElem?_pos xs _ room]
    change some (xs.toSubarray.get ⟨_,_⟩) = _
    simp [Subarray.get,Array.toSubarray]
  · rw [getElem?_neg xs.toSubarray pre.length (by rwa [size]),getElem?_neg xs _ room]

variable {s : Bank}

theorem load (site : q.code[pc]? = some (.step (.load dst src index) yes no))
    (held : readWords (packed n s) src = .ok xs.toSubarray)
    (at_ : readArg (packed n s) index = .ok i.toUInt64) (fits : i < UInt64.size)
    (pos : Position xs i (a::as)) (next : At p pol q n yes m (s.put dst a) P) : At p pol q n pc m s P := by
  refine At.write site dst a ?_ next
  simp [runOp,held,at_,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fits,pos.index,
    Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem eof (site : q.code[pc]? = some (.step (.load dst src index) yes no))
    (held : readWords (packed n s) src = .ok xs.toSubarray)
    (at_ : readArg (packed n s) index = .ok i.toUInt64) (fits : i < UInt64.size)
    (pos : Position xs i []) (next : At p pol q n no m s P) : At p pol q n pc m s P := by
  refine At.advance site (ok := false) ?_ next
  simp [runOp,held,at_,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fits,pos.index]

theorem cmp (site : q.code[pc]? = some (.step (.cmp .eq x y) yes no)) (a b : UInt64)
    (same : runOp pol (packed n s) m (.cmp .eq x y) = .ok ⟨a == b,packed n s,m⟩)
    (yes_ : a = b → At p pol q n yes m s P) (no_ : a ≠ b → At p pol q n no m s P) : At p pol q n pc m s P := by
  refine At.advance site same ?_
  by_cases h : a = b
  · simpa [h] using yes_ h
  · simpa [h] using no_ h

theorem increment (i : Nat) : i.toUInt64 + 1 = (i+1).toUInt64 := by simp

def pairBank (x y : Value) (s : Bank) := (s.set 0 (ref x)).set 1 (ref y)

end Owner

end ViveProofs.Libraries.StructuralKeys
