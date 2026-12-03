-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Calls
import Vive.Core.Reference.SlotTransfer
import ViveProofs.ABI.Mapped.Bodies.Frames

namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped.Body (Cells Space Invocation)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s out : Slots}
variable {src dest : Context} {xs : List Nat} {call : Invocation}

theorem Holds.within (have_ : Holds schema space mem r c s) (mem_ : (i,t) ∈ r) : i < s.size := by
  obtain ⟨_,_,_,sy⟩ := (have_ mem_).present
  cases h : s[i]? with
  | none => simp [h] at sy
  | some y => exact (Array.getElem?_eq_some_iff.mp h).1

theorem entry_size {q : CheckedProc} {args : Slots} (size : args.size = q.decl.args.length) :
    (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,size]

theorem restored_size (s : Slots) (xs : List Nat) (out : Slots) :
    (SlotTransfer.restored s xs out).size = s.size := by
  simp [SlotTransfer.restored,restoreArgs_size,moveArgs_size]

theorem entered (send : passes src dest r xs call) (current : Holds schema space mem r c s) :
    call.ready c ∧ (entrySlots dest.proc (SlotTransfer.actuals s xs)).size = dest.proc.decl.slots.length ∧
      Holds schema space mem (inputs dest.proc) (call.passed c) (entrySlots dest.proc (SlotTransfer.actuals s xs)) := by
  obtain ⟨_,_,size,_,ready,items⟩ := send
  refine ⟨?_,entry_size (by simpa using size),?_⟩
  · intro a h
    rcases ready a h with addr|⟨⟨i,t⟩,fact,rfl⟩
    · exact .inl addr
    · obtain ⟨x,_,hx,_⟩ := (current fact).present
      exact .inr (by simp [hx])
  · intro i t hit
    have supply := items (i,t) hit
    unfold supplies at supply
    split at supply <;> try contradiction
    rename_i a pos
    have room := current.within supply.2
    rw [SlotTransfer.entered_slot supply.1 room]
    simpa [Invocation.passed,pos] using current supply.2

theorem restored (size : s.size = src.proc.decl.slots.length) (sent : restores src dest r xs call b k)
    (current : Holds schema space mem r c s) (returned : Holds schema space mem (results dest.proc b) child out) :
    Holds schema space mem (src.row k) (call.restore c child) (SlotTransfer.restored s xs out) := by
  intro i t hit
  have source := sent.2.2 (i,t) hit
  unfold receives at source
  unfold Invocation.restore
  split at source
  · rename_i at_
    rw [at_,SlotTransfer.outside source.1]
    exact current source.2
  · rename_i j at_
    obtain ⟨inside,once,pos,from_⟩ := source
    rw [at_,SlotTransfer.returns_to once pos (size ▸ inside) (returned.within from_)]
    exact returned from_

end ViveProofs.ABI.Mapped.Bodies
