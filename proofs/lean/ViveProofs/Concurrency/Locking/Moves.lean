-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Frames
import Vive.Core.Reference.Interleaving.CallTree.Visit

/-! # The held bit after a selected operation

    Non-call instructions preserve the bit. Provider replies use
    their declared transition. A launch is unheld and installs
    an unheld frame at each child; collection restores the parked
    caller at the selected continuation with the bit clear. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {tab : Table} {p : Checked} {a b : Activation}

private theorem noncall (h : CallTree.Change policy d slots mem op out) : primitive op := by
  cases h with
  | value run => exact primitive_of_run run
  | denied can => cases op <;> first | rfl | contradiction
  | scheduled seen => cases seen <;> rfl

theorem Here.instruction (here : Here tab a.frame a.stack held) (valid : closed p tab) (body : Blocking.Body p a)
    (site : a.frame.proc.code[a.frame.pc]! = .step op y n) (act : CallTree.Change policy a.frame.proc.decl a.frame.slots mem op out)
    (frame : b.frame = CallTree.next a.frame y n out.ok out.slots) (stack : b.stack = a.stack) :
    Here tab b.frame b.stack held := by
  obtain ⟨_,old,loc⟩ := here
  have entered : a.frame.proc.code[a.frame.pc]? = some (.step op y n) :=
    by rw [getElem?_pos a.frame.proc.code _ body.inside,←getElem!_pos a.frame.proc.code _ body.inside,site]
  have next := (loc.at valid body.present entered).advance entered (noncall act) out.ok
  rw [frame,stack]
  exact ⟨_,old,next⟩

theorem Here.replies (here : Here tab a.frame a.stack held) (valid : closed p tab) (body : Blocking.Body p a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args ws) y n))
    (found : Machine.findProc p name = .ok q) (leaf : q.decl.nativeLeaf = some op) :
    ∃ k, kind q.decl = some k ∧ k.allowed held ∧ ∀ parents out,
      Here tab (Provider.resume a.frame args parents y n out) a.stack (k.after held out.ok) := by
  obtain ⟨_,saved,loc⟩ := here
  have target := (loc.at valid body.present site).called (Blocking.procedure (Hosted.found found))
  obtain ⟨k,kind,allow,at_⟩ := target.native (by rw [leaf]; rfl)
  exact ⟨k,kind,allow,fun _ out => ⟨_,saved,at_ out.ok⟩⟩

theorem Here.forked (here : Here tab a.frame a.stack held) (valid : closed p tab) (body : Blocking.Body p a)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok f) :
    held = false ∧ Parked tab (suspend a f) f ∧ Worker tab f.left.name ∧ Worker tab f.right.name := by
  obtain ⟨_,saved,loc⟩ := here
  have start := (ParallelReturn.site_calls _ _ _ site).2.1
  obtain ⟨next,_,found,facts⟩ := (loc.at valid body.present start).gate
  cases Except.ok.inj (site.symm.trans found)
  exact ⟨next,⟨_,saved,facts.resume⟩,facts.left,facts.right⟩

theorem Parked.resume (parent : Parked tab a f) :
    Here tab (CallTree.merge a.frame f l xs r ys) a.stack false := by
  obtain ⟨_,stack,sites⟩ := parent
  exact ⟨_,stack,sites l r⟩

end ViveProofs.Concurrency.Locking
