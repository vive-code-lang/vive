-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Calls
import Vive.Core.Reference.SlotTransfer
import ViveProofs.ABI.Mapped.Bodies.Frames

namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference
open Vive.C.Mapped.Body (Cells Space Invocation)
variable {schema : Schema} {space : Space} {mem : Memory} {r : Row} {c : Cells} {s out : Slots}
variable {src : Context} {dest : Receiver} {xs : List Nat} {call : Invocation}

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

theorem passed (send : passes src dest r xs call) (current : Holds schema space mem r c s) :
    call.ready c ∧ (SlotTransfer.actuals s xs).size = dest.proc.decl.args.length ∧
      Holds schema space mem (inputs dest.proc) (call.passed c) (SlotTransfer.actuals s xs) := by
  obtain ⟨_,_,size,_,ready,items⟩ := send
  refine ⟨?_,by simpa using size,?_⟩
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
    rw [SlotTransfer.actuals_slot supply.1 room]
    simpa [Invocation.passed,pos] using current supply.2

theorem entered (send : passes src dest r xs call) (current : Holds schema space mem r c s) :
    call.ready c ∧ (entrySlots dest.proc (SlotTransfer.actuals s xs)).size = dest.proc.decl.slots.length ∧
      Holds schema space mem (inputs dest.proc) (call.passed c) (entrySlots dest.proc (SlotTransfer.actuals s xs)) := by
  obtain ⟨ready,sz,live⟩ := passed send current
  refine ⟨ready,entry_size sz,?_⟩
  intro i ty fact
  have inside := live.within fact
  simpa [entrySlots,Array.getElem?_append_left inside] using live fact

def Same (dest : Receiver) (before after_ : Vive.C.Mapped.Body.Cells) :=
  ∀ i, dest.fixed i → after_ i = before i

private theorem retained (how : route dest call i j)
    (kept : Same dest (call.passed c) child) :
    call.restore c child i = child j := by
  rcases how with ptr | ⟨none_,fixed,pos⟩
  · simp [Invocation.restore,ptr]
  obtain ⟨a,hit,slot⟩ := Option.map_eq_some'.mp pos
  simp [Invocation.restore,none_,kept _ fixed,Invocation.passed,hit,slot]

theorem restored (size : s.size = src.proc.decl.slots.length) (sent : restores src dest r xs call b k)
    (current : Holds schema space mem r c s)
    (kept : Same dest (call.passed c) child)
    (returned : Holds schema space mem (results dest.proc b) child out) :
    Holds schema space mem (src.row k) (call.restore c child) (SlotTransfer.restored s xs out) := by
  intro i t hit
  rcases sent.2.2 (i,t) hit with ⟨absent,none_,had⟩ | ⟨used,inside,all⟩
  · simpa [Invocation.restore,none_,SlotTransfer.outside absent] using current had
  · obtain ⟨j,pos,placed⟩ := SlotTransfer.received (out := out) used (size ▸ inside)
    obtain ⟨fact,via⟩ := all j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).1) pos
    rw [retained via kept,placed (returned.within fact)]
    exact returned fact

end ViveProofs.ABI.Mapped.Bodies
