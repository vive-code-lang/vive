-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Directory

/-! Physical metadata operations at directory and successor
    addresses. Reads work through shared references. The empty
    owner follows the ordinary absent-link edge. -/
namespace Vive.Core.Reference.Library.WordSet.Directory

variable {d : Directory} {p : Addr}
def Holds (s : Slots) (i : Nat) (d : Directory) :=
  liveAt s i = .ok d.owner ∨ liveAt s i = .ok (.reference d.owner)
theorem Holds.slice (l : Holds s j d) : readWords s j = .ok d.cells.toSubarray := by
  rcases l with e | e <;> rw [readWords,e] <;> rfl
theorem Holds.length (l : Holds s j d) : readLength s j = .ok (words d.cap) := by
  rcases l with e | e <;> simp [readLength,e,owner,size,bind,Except.bind,pure,Except.pure]

private theorem view (xs : Array UInt64) (i : Nat) : xs.toSubarray[i]? = xs[i]? := by
  have same : xs.toSubarray.size=xs.size := by simp [Array.toSubarray,Subarray.size]
  by_cases h : i < xs.size
  · have v : i < xs.toSubarray.size := by rw [same]; exact h
    rw [getElem?_pos xs.toSubarray _ v,getElem?_pos xs _ h]
    change some (xs.toSubarray.get ⟨_,v⟩) = _
    simp [Subarray.get,Array.toSubarray]
  · rw [getElem?_neg xs.toSubarray _ (by rw [same]; exact h),getElem?_neg xs _ h]
theorem load (l : Holds s j d) (cap : d.cap≤limit) (inside : p.backed d.cap)
    (arg : readArg s a = .ok (p.offset d.cap).toUInt64) :
    runOp policy s m (.load k j a) = .ok ⟨true,s.set! k (word (d.links p)),m⟩ := by
  have fit := Nat.lt_trans (p.index inside) (fits cap)
  simp only [runOp,l.slice,arg,bind,Except.bind,pure,Except.pure,view,UInt64.toNat_ofNat_of_lt' fit,d.read p inside,word]
theorem missing (l : Holds s j d) (eq : d.cap=0) (arg : readArg s a = .ok n) :
    runOp policy s m (.load k j a) = .ok ⟨false,s,m⟩ := by
  have size_ : d.cells.size=0 := by rw [size,eq]; rfl
  have no := getElem?_neg d.cells n.toNat (show ¬ n.toNat < d.cells.size by omega)
  simp only [runOp,l.slice,arg,bind,Except.bind,pure,Except.pure,view,no]

theorem assign (d : Directory) (inside : p.backed d.cap) (v) :
    (d.set p v).cells=d.cells.set! (p.offset d.cap) v := by
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds,set]
  · intro i a b
    have index : i<d.cells.size := by simpa [Array.set!_eq_setIfInBounds] using b
    have name : (addr d.cap i=p) ↔ p.offset d.cap=i :=
      ⟨fun e => by rw [←e,addressed],fun e => by rw [←e,located inside]⟩
    simp only [Array.set!_eq_setIfInBounds,Array.getElem_setIfInBounds index]
    simp [cells,set,write,name]
theorem store (l : liveAt s j=.ok d.owner) (cap : d.cap≤limit) (inside : p.backed d.cap)
    (arg : readArg s a=.ok (p.offset d.cap).toUInt64) (value : readArg s b=.ok v) :
    runOp policy s m (.store j a b) = .ok ⟨true,s.set! j (some (d.set p v).owner),m⟩ := by
  have fit := Nat.lt_trans (p.index inside) (fits cap)
  simp only [runOp,l,owner,arg,value,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fit,size,
    Nat.not_le.mpr (p.index inside),↓reduceIte,assign d inside v]
  rfl

end Vive.Core.Reference.Library.WordSet.Directory
