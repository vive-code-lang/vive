-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires.Guard
import Vive.Examples.DurableKV.Commit
import Vive.Core.Reference.Provider.Requires.Scope

namespace Vive.Examples.DurableKV
open Core Reference Provider Requires
open Interleaving
open Hosted (focus)

/-- Acknowledgement must use the store and receipt of an immediately
    successful commit. Every incoming edge is checked. -/
def guardsAck (q : CheckedProc) (commit ack : String) (packet : Nat) :=
  Schedule.descriptor q packet && q.code.toList.zipIdx.all fun (ins,pc) =>
    match ins with
    | .step (.call name _ xs ws) .. =>
      name != ack || match xs with
        | [store,receipt,_] =>
          ws.isEmpty && store != packet && store != receipt && guarded q commit [store,packet,receipt] pc
        | _ => false
    | _ => true

private theorem atAck {pc : Nat}
    (control : guardsAck q commitName ack packet = true)
    (site : q.code[pc]? = some (.step (.call ack ts xs ws) y n)) :
    Schedule.descriptor q packet = true ∧ ∃ store receipt response, xs = [store,receipt,response] ∧
      ws = [] ∧ store ≠ packet ∧ store ≠ receipt ∧ guarded q commitName [store,packet,receipt] pc = true := by
  obtain ⟨desc,edges⟩ := Bool.and_eq_true_iff.mp control
  have arg := List.all_eq_true.mp edges (.step (.call ack ts xs ws) y n,pc)
    (List.mem_zipIdx_iff_getElem?.mpr (by simpa using site))
  dsimp only at arg
  simp only [bne_self_eq_false,Bool.false_or] at arg
  split at arg <;> try contradiction
  simp only [Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff] at arg
  exact ⟨desc,_,_,_,rfl,arg.1.1.1,arg.1.1.2,arg.1.2,arg.2⟩

/-- The last replies in this invocation come from the successful
    commit. The file descriptor is projected from the store passed to
    acknowledgement and all byte ranges refer to the original packet. -/
theorem Journal.acknowledgement {pc packet : Nat} {ack : String} {xs : List Nat} {v : ByteView}
    {path : Hosted.Path p policy q (entrySlots q args) pc s}
    (j : Journal p name writer sync) (invoked : Trail path replies)
    (cert : Hosted.Certificate source p root) (views : Hosted.views p cert.frame.names = true)
    (here : Hosted.Registered p cert.frame.names q) (size : args.size = q.decl.args.length)
    (control : guardsAck q name ack packet = true)
    (site : q.code[pc]? = some (.step (.call ack ts xs ws) y n))
    (input : args[packet]! = some (.byteView v)) (fits : v.length < 2^64)
    (reports : ∀ r ∈ replies, BoundedCount writer r) :
    ws = [] ∧ ∃ early committed, replies = early ++ committed ∧
      Committed writer sync (gatherArgs s xs)[0]! v committed := by
  obtain ⟨descriptor,store,ticket,response,rfl,rfl,packetNe,ticketNe,prior⟩ := atAck control site
  let params := [store,packet,ticket]
  obtain ⟨i,_,_,old,early,calls,_,slots,invoke,⟨history,_⟩,found,result,frame,events⟩ := invoked.preceding prior
  have limit := (cert.control.body here).calls invoke found
  have extent : old.size = q.decl.slots.length := by
    rw [Provider.History.frame_size history]
    simp [entrySlots,size,Proc.slots]
  have valid : store < old.size := by rw [extent]; exact limit.2.1 store (by simp)
  have present : packet < args.size := by
    rw [CallInventory.value_eq_join] at input
    by_cases small : packet < args.size
    · exact small
    · simp [Array.getElem?_eq_none (Nat.le_of_not_gt small)] at input
  have body : old[packet]! = some (.byteView v) := by
    rw [CallInventory.value_eq_join,Hosted.Path.descriptor history cert.control views here descriptor,
      ← CallInventory.value_eq_join,entrySlots_value present]
    exact input
  rw [events] at reports
  obtain ⟨same,order⟩ := j.successful found result
    (fun r inLog => reports r (List.mem_append_right _ inLog))
    (by simp) ((gatherArgs_value old params rfl).trans body) fits
  have retained := SlotTransfer.restored_value old slots params (i := store) (j := 0) ⟨rfl,by simp [params,packetNe,ticketNe]⟩ valid
  refine ⟨rfl,early,calls,events,?_⟩
  rw [gatherArgs_value (i := store) (j := 0) s [store,ticket,response] rfl,frame,retained,same]
  exact order

/-- Only actual prepared calls and replies to the recognized write
    provider owe the count bound. -/
def Counts (p : Checked) (driver : Hosted.Driver σ) (writer : NativeLeaf) :=
  ∀ a (r : Hosted.Request p a) m host out next, Hosted.Receipt driver r m host out next →
    BoundedCount writer ⟨r.leaf,r.actual,out.ok,out.slots⟩

private theorem Picked.counts {e : Hosted.Event driver p cfg policy t w host u v h}
    (seen : Picked route e replies) (counts : Counts p driver writer) : ∀ r ∈ replies, BoundedCount writer r := by
  induction seen with
  | ordinary | wait | leftOnly | rightOnly => simp
  | left _ ih | right _ ih => exact ih
  | @call _ _ _ _ _ r receipt =>
    intro reply hit
    cases List.mem_singleton.mp hit
    exact counts _ r _ _ _ _ receipt

theorem Transcript.counts (trace : Transcript driver p cfg policy admit route t w host ticks u v h replies)
    (counts : Counts p driver writer) : ∀ r ∈ replies, BoundedCount writer r := by
  induction trace with
  | empty => simp
  | next _ first _ ih =>
    intro r hit
    exact (List.mem_append.mp hit).elim (Picked.counts first counts r) (ih r)

/-- The first schedule segment can include arbitrary launches and
    completed invocations. Only replies to this active worker in the
    second segment can satisfy the journal's ordering requirement. -/
theorem Journal.scheduled {cert : Hosted.Certificate source p root} {a b : Scheduler.Activation} {inputs : Slots}
    (j : Journal p name writer sync) (control : guardsAck q name ack packet = true)
    (views : Hosted.views p cert.frame.names = true) (here : Hosted.Registered p cert.frame.names q)
    (typed : FrameOccupancy.Composition.Inputs p.records cert.proc.decl inputs)
    (answers : Hosted.Respondent p cert.frame.names driver) (counts : Counts p driver writer)
    (began : Hosted.run driver p cfg policy (Execution.start cert.proc inputs banks)
      (initial,state) earlier admit = .ok (t,w,host))
    (start : focus route t = some a) (entry : a.frame = Machine.frame q args)
    (arity : args.size = q.decl.args.length) (input : args[packet]! = some (.byteView v)) (fits : v.length < 2^64)
    (scope : Active driver p cfg policy admit route a.stack.length t w host ticks)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,world,next))
    (last : focus route u = some b) (level : b.stack.length = a.stack.length)
    (site : b.frame.proc.code[b.frame.pc]? = some (.step (.call ack ts xs ws) y n)) :
    ws = [] ∧ ∃ early committed, Transcript driver p cfg policy admit route t w host ticks u world next
      (early ++ committed) ∧ Committed writer sync (gatherArgs b.frame.slots xs)[0]! v committed := by
  obtain ⟨valid,_⟩ := Hosted.prefixes typed answers began
  obtain ⟨same,_,log,_,recorded⟩ := Requires.scheduled valid cert.control answers start entry scope ran last level
  rw [same] at site
  obtain ⟨plain,early,done,rfl,ordered⟩ := j.acknowledgement recorded cert views here arity control site input fits (Transcript.counts log counts)
  exact ⟨plain,early,done,log,ordered⟩

end Vive.Examples.DurableKV
