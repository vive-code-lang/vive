-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Receipt
import Vive.Compiler.Correspondence.Tasks.History.Fields

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Prefix (Demand Values)
open Reply (Buffer Outcome signature)
open Scheduler (Activation)
open Scheduling (Side)
open Partition (Gate view)

structure Batch where
  children : List Demand
  fore : Option Demand
  windows : List ByteView
  last : ByteView

def Batch.cons (b : Batch) (child : Demand) (window : ByteView) :=
  {b with children := child :: b.children,windows := window :: b.windows}

def Batch.fulfilled (b : Batch) (p : Checked) (v : Values) (log : List Stamp) (path : List Side)
    (buf : Buffer) (tag : Bool) (out : Slots) :=
  Coded buf out ∧ Receipt p v log path b.children b.fore b.windows b.last (buf.outcome tag out)

def Batch.ready (b : Batch) (p : Checked) (v : Values) (log : List Stamp) (path : List Side)
    (buf : Buffer) (a : Activation) (root : ByteView) (finish : Returned) :=
  ∃ hs bs out, Part p path log (.active (resumed a hs bs 4 out)) finish ∧
    a.frame.proc.code[4]? = some (.ret true) ∧ out[0]? = some (view root) ∧ b.fulfilled p v log path buf true out

def Batch.delivered (b : Batch) (p : Checked) (v : Values) (log : List Stamp) (path : List Side)
    (buf : Buffer) (a : Activation) (root : ByteView) (finish : Returned) :=
  (b.children ≠ [] → b.ready p v log path buf a root finish) ∧
  (a.stack = [] → b.fulfilled p v log path buf finish.ok finish.slots)

theorem ready_delivered {batch : Batch} (r : batch.ready p v log path buf a root finish) :
    batch.delivered p v log path buf a root finish := by
  refine ⟨fun _ => r, fun empty => ?_⟩
  obtain ⟨_,_,_,part,stop,_,receipt⟩ := r
  obtain ⟨first,second⟩ := part.terminal empty stop
  rw [first,second]
  exact receipt

variable {a : Activation} {rest : Slots} {gate : Gate p a.frame.proc dir rest.size}
variable {buf : Buffer} {batch : Batch} {worker : Demand}

/-- Recover a group result from one gate in the journal. Its
    child and the remaining launches have separate addresses,
    even when all source calls resolve to the same declaration. -/
theorem node (x : Reply.Projection gate (buf.layout (signature worker)))
    (child : ∀ rb, Assignment v worker window (childWorker gate base pivot rb))
    (later : ∀ lb done, Part p (path ++ [.left]) log (.active (nextWorker gate base pivot lb)) done →
      batch.fulfilled p v log (path ++ [.left]) buf done.ok done.slots)
    (h : Part p path log (.active (Reply.standing gate a base pivot bank)) finish) :
    (batch.cons worker window).ready p v log path ((buf.layout (signature worker)).buffer (rest.size+2)) a base finish := by
  let d := Reply.standing gate a base pivot bank
  have site : Parallel.site d.frame.proc d.frame.pc = .ok gate.site := gate.found
  rcases Part.dispatch gate h with ⟨no,part⟩ | ⟨lb,rb,issued,part⟩
  · let dummy : Reply.Frames := ⟨#[],#[]⟩
    change Part p path log (.active (landed d gate.site .denied dummy d.held d.banks)) finish at part
    obtain ⟨hs,bs,out,next,fields,root⟩ := Part.project x part
    refine ⟨hs,bs,out,next,gate.helper.site 4,root,coded fields (by simp),?_⟩
    rw [fields.outcome]
    have name : gate.child.proc.decl.name = gate.site.right.name := by
      simpa using List.find?_some (Interleaving.procedure gate.child.found)
    exact .unstarted site (name.symm.trans (child #[]).role.worker.1) no
  · obtain ⟨l,r,held,bs,w,first,second,join,_,more⟩ := part.join
    obtain ⟨typed,values⟩ := later lb l first
    let slots : Reply.Frames := ⟨l.slots,r.slots⟩
    change Part p path log (.active (landed d gate.site (.joined l.ok r.ok) slots held bs)) finish at more
    obtain ⟨hs,bs,out,next,fields,root⟩ := Part.project x more
    refine ⟨hs,bs,out,next,gate.helper.site 4,root,coded fields (fun _ => typed),?_⟩
    rw [fields.outcome]
    exact .forked site issued (child rb) first second join values

end Vive.Compiler.Correspondence.Tasks.History
