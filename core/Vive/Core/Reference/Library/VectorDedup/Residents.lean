-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

/-! Loans from the distinct prefix of a vector carry no disposal duty. -/
namespace Vive.Core.Reference.Library.VectorDedup
open Machine

structure Residents where
  cap : Nat
  items : List Value
  fit : items.length < UInt64.size

def Residents.vector (i : Residents) := Value.buffer i.cap i.items.toArray
def Residents.ref (i : Residents) := Value.reference i.vector
def position (pos : Option Nat) := pos.map fun j => Value.word j.toUInt64

def view (x : Value) := some (Value.reference x)

theorem drop_ref (held : liveAt s j = .ok (.reference v)) :
    runOp pol s m (.drop j) = .ok ⟨true,s.set! j none,m⟩ := by
  simp only [runOp,held,Reference.release,bind,Except.bind,pure,Except.pure]

theorem drop_word (held : liveAt s i = .ok (.word v)) :
    runOp pol s m (.drop i) = .ok ⟨true,s.set! i none,m⟩ := by
  simp only [runOp,held,Reference.release,bind,Except.bind,pure,Except.pure]

theorem borrow (i : Residents) (stored : liveAt f 0 = .ok i.ref)
    (idx : readArg f arg = .ok j.toUInt64) (fit : j < UInt64.size) :
    runOp pol f m (.borrowCell dst 0 arg) = .ok (match i.items[j]? with
      | none => ⟨false,f,m⟩
      | some x => ⟨true,f.set! dst (view x),m⟩) := by
  have cell : i.items.toArray[j]? = i.items[j]? := by simp
  simp only [runOp,idx,stored,Residents.ref,Residents.vector,UInt64.toNat_ofNat_of_lt' fit,cell,bind,Except.bind,pure,Except.pure]
  cases i.items[j]? <;> rfl

theorem Residents.next (i : Residents) (present : i.items = kept ++ x::xs) :
    kept.length+1 < UInt64.size ∧ i.items[kept.length+1]? = xs.head? := by
  let j := kept.length+1
  have fit : j < UInt64.size := by
    have h := i.fit
    simp only [present,List.length_append,List.length_cons] at h
    unfold j;omega
  have cell : i.items[j]? = xs.head? := by
    rw [present,List.getElem?_append,if_neg (by unfold j;omega),
      show j-kept.length = 1 by unfold j;omega]
    cases xs <;> rfl
  exact ⟨fit,cell⟩

end Vive.Core.Reference.Library.VectorDedup
