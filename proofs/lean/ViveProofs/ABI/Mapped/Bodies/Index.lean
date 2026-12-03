-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Frames

namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped
open Body (Space Datum Cells Span)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s : Slots}

/-- Both machines select the same element on an admitted index.
An out-of-range access takes the refusal edge with the original
frame, before any element is accessed. -/
theorem indexed (current : Holds schema space mem r c s) (access : Access schema r src idx) (dst : Nat) :
    ∃ v i, c src = some (.sequence v) ∧ Body.word c idx = some i ∧
      if i < v.count then
        ∃ x y, access.physical.load space v i = some x ∧
          runOp policy s mem (.host (.get dst src idx)) = .ok ⟨true,s.set! dst (some y),mem⟩ ∧
          Rep schema space mem (.host access.kind.type) (some x) (some y)
      else runOp policy s mem (.host (.get dst src idx)) = .ok ⟨false,s,mem⟩ := by
  obtain ⟨i,word,ref⟩ := current.wordAt access.index
  obtain ⟨_,_,phys,seen,rep⟩ := current.get access.member
  cases rep with
  | @sequence _ ty first stop v cells sel fits size bound contents =>
    refine ⟨v,i,phys,word,?_⟩
    split
    · rename_i h
      have inside : i.toNat < v.count.toNat := h
      have good : ¬ first + i.toNat ≥ stop := by omega
      have agree := (Rep.item (.sequence sel fits size bound contents) access.expected i inside).2
      obtain ⟨x,y,cx,sy⟩ := agree.present
      have yval : cells[first+i.toNat]! = y := by
        obtain ⟨hi,hy⟩ := Array.getElem?_eq_some_iff.mp sy
        simpa [getElem!_pos cells (first+i.toNat) hi] using hy
      rw [cx,sy] at agree
      refine ⟨x,y,cx,?_,agree⟩
      simp [runOp,hostOp,hostResult,Vive.HostView.Operation.destination,seen,ref,good,yval,bind,Except.bind,pure,Except.pure]
    · rename_i h
      have outside : ¬ i.toNat < v.count.toNat := h
      have bad : first + i.toNat ≥ stop := by omega
      simp [runOp,hostOp,hostResult,seen,ref,bad,bind,Except.bind,pure,Except.pure]

end ViveProofs.ABI.Mapped.Bodies
