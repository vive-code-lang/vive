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

theorem passed (send : passes src dest r xs call) (current : Holds schema space mem r c s) :
    call.ready c ∧ (gatherArgs s xs).size = dest.proc.decl.args.length ∧
      Holds schema space mem (inputs dest.proc) (call.passed c) (gatherArgs s xs) := by
  obtain ⟨_,size,_,ready,items⟩ := send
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
    call.ready c ∧ (entrySlots dest.proc (gatherArgs s xs)).size = dest.proc.decl.slots.length ∧
      Holds schema space mem (inputs dest.proc) (call.passed c) (entrySlots dest.proc (gatherArgs s xs)) := by
  obtain ⟨ready,sz,live⟩ := passed send current
  refine ⟨ready,entrySlots_width sz,?_⟩
  intro i ty fact
  have inside := live.within fact
  simpa [entrySlots_arg inside] using live fact

def Same (dest : Receiver) (before after_ : Vive.C.Mapped.Body.Cells) :=
  ∀ i, dest.fixed i → after_ i = before i

private theorem retained (how : route dest call i j)
    (kept : Same dest (call.passed c) child) :
    call.restore c child i = child j := by
  rcases how with ptr | ⟨none_,fixed,pos⟩
  · simp [Invocation.restore,ptr]
  obtain ⟨a,hit,slot⟩ := Option.map_eq_some'.mp pos
  simp [Invocation.restore,none_,kept _ fixed,Invocation.passed,hit,slot]

/-- Constructors and calls can place a result ahead of its logical
    location. Each C jump then consumes one pending Core transfer. -/
inductive Position (schema : Schema) (space : Space) (mem : Memory) (policy : RunPolicy)
    (w : Context) : Nat → Cells → Slots → Prop where
  | atLabel (inside : w.active pc) (paired : Holds schema space mem (w.row pc) cells slots) :
      Position schema space mem policy w pc cells slots
  | pending (site : w.proc.code[pc]? = some (.step op y n))
      (read : w.worker.fetch (Vive.C.label pc) = some (.jump (Vive.C.label y)))
      (ran : runOp policy slots mem op = .ok ⟨true,t,mem⟩) (size : t.size = slots.size)
      (next : Position schema space mem policy w y cells t) :
      Position schema space mem policy w pc cells slots

theorem restored (size : s.size = src.proc.decl.slots.length) (sent : restores src dest r xs call b k)
    (current : Holds schema space mem r c s)
    (kept : Same dest (call.passed c) child)
    (returned : Holds schema space mem (results dest.proc b) child out) :
    Position schema space mem policy src k (call.restore c child) (SlotTransfer.restored s xs out) := by
  let ss := SlotTransfer.restored s xs out
  have at_ {dst i t} (via : receives src dest r xs call (results dest.proc b) dst (i,t)) :
      Rep schema space mem t (call.restore c child dst) ss[i]?.join := by
    rcases via with ⟨rfl,absent,none_,had⟩ | ⟨used,inside,all⟩
    · simpa [ss,Invocation.restore,none_,SlotTransfer.outside absent] using current had
    · obtain ⟨j,pos,placed⟩ := SlotTransfer.received (out := out) used (size ▸ inside)
      obtain ⟨fact,route_⟩ := all j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).1) pos
      rw [retained route_ kept,show ss[i]? = out[j]? from placed (returned.within fact)]
      exact returned fact
  rcases sent.2 with ⟨active,all⟩ | m
  · exact .atLabel active (fun h => at_ (all _ h))
  unfold moved at m
  split at m <;> try contradiction
  rename_i temp dst y n site
  obtain ⟨read,room,next,fresh,others⟩ := m
  have paired := at_ fresh
  obtain ⟨_,value,_,sy⟩ := paired.present
  have live : liveAt ss temp = .ok value := by rw [liveAt,sy]
  let final := (ss.set! temp none).set! dst (some value)
  refine .pending (t := final) site read ?_ (by simp [final,ss]) (.atLabel next ?_)
  · change runOp _ ss _ _ = _
    simp [runOp,live,final,bind,Except.bind,pure,Except.pure]
  · intro i t hit
    rcases others (i,t) hit with eq | ⟨a,z,taken⟩
    · cases eq
      have valid : dst < ss.size := by simpa [ss,SlotTransfer.restored_size,size] using room.1
      rw [sy] at paired
      simpa [final,Array.set!_eq_setIfInBounds,valid] using paired
    · simpa [final,Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne a.symm,Array.getElem?_setIfInBounds_ne z.symm] using at_ taken

end ViveProofs.ABI.Mapped.Bodies
