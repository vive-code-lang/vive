-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Frame
import Vive.Compiler.Correspondence.Tasks.Calls

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Interleaving (plainCut noGrants)
open Calls (Call)

theorem Part.invoke {call : Call} (h : Part p path log (.active call.from_) finish)
    (held : call.from_.held = noGrants)
    (at_ : call.from_.frame.proc.code[call.from_.frame.pc]? =
      some (.step (.call name types call.args windows) call.yes call.no))
    (prep : prepareCall call.from_.frame.slots call.args windows = .ok (some (inputs,call.parents)))
    (body : Interleaving.Body p name)
    (cut : Capabilities.callCut call.from_.frame.proc call.from_.frame.pc body.proc.decl = plainCut) :
    ∃ banks, Part p path log (.active (call.enter body.proc inputs banks)) finish := by
  obtain ⟨cfg,policy,w,_,_,ran,_,part⟩ := h.ordinary at_ ⟨body⟩
  obtain ⟨banks,_,step,_⟩ := call.passed (cfg := cfg) (policy := policy) (world := w) (tick := 0) held at_ prep body cut
  cases ran.symm.trans step
  exact ⟨banks,part⟩

/-- A frame after a worker reply. The scheduler has recombined
    its grants and bank bindings before each ordinary return. -/
def resumed (a : Activation) (held : Standard.Local) (banks : Array System.Row) (pc : Nat) (slots : Slots) :=
  {a with frame := ⟨a.frame.proc,pc,slots⟩,held,banks}

private theorem received {q : CheckedProc} (call : Call) (done : q.code[pc]? = some (.ret tag))
    (ran : Scheduler.active p cfg policy (resumed (call.enter q inputs banks) hs bs pc slots) w = .ok (t,v)) :
    ∃ held bank, t = .active (resumed call.from_ held bank (if tag then call.yes else call.no) (call.restore slots)) := by
  simp only [resumed,Call.enter,Scheduler.active,Scheduler.advanceFrame,Machine.advance,Machine.frame,
    Interleaving.hit done,done,Scheduler.allocation?,Call.save,Call.back,bind,Except.bind,pure,Except.pure] at ran
  split at ran <;> cases ran
  exact ⟨_,_,rfl⟩

theorem Part.resume {call : Call} {q : CheckedProc}
    (h : Part p path log (.active (resumed (call.enter q inputs banks) hs bs pc slots)) finish)
    (done : q.code[pc]? = some (.ret tag)) :
    ∃ held bank, Part p path log (.active (resumed call.from_ held bank (if tag then call.yes else call.no) (call.restore slots))) finish := by
  obtain ⟨_,_,_,_,_,ok,_,rest⟩ := h.ordinary done True.intro
  obtain ⟨_,_,rfl⟩ := received call done ok
  exact ⟨_,_,rest⟩

end Vive.Compiler.Correspondence.Tasks.History
