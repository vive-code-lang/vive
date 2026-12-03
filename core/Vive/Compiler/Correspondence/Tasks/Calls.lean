-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running

namespace Vive.Compiler.Correspondence.Tasks.Calls
open Core Reference
open Scheduler (Activation)
open Interleaving (plainCut noGrants)

def stage (a : Activation) (banks : Array System.Row) (pc : Nat) (slots : Slots) :=
  {a with frame := {a.frame with pc,slots},banks}

/-- A plain helper call parks its caller's arguments and stores
    the original byte descriptors. The continuation and bank stack
    are shared by the preflight and return proofs. -/
structure Call where
  from_ : Activation
  args : List Nat
  parents : List (Nat × ByteView)
  yes : Nat
  no : Nat

def Call.parked (c : Call) := moveArgs c.from_.frame.slots c.args

def Call.back (c : Call) : Machine.Continuation :=
  ⟨{c.from_.frame with slots := c.parked},c.args,c.parents,c.yes,c.no⟩

def Call.save (c : Call) : Scheduler.Saved :=
  ⟨plainCut,noGrants,c.from_.banks,c.args,c.from_.frame.proc.decl.body[c.from_.frame.pc]!.tailCall⟩

def Call.enter (c : Call) (q : CheckedProc) (args : Slots) (banks : Array System.Row) : Activation :=
  ⟨Machine.frame q args,c.back :: c.from_.stack,noGrants,banks,c.save :: c.from_.saved⟩

def Call.restore (c : Call) (outputs : Slots) := restoreArgs c.parked c.args (restoreParents c.parents outputs)

def Call.resume (c : Call) (banks : Array System.Row) (ok : Bool) (outputs : Slots) :=
  stage c.from_ banks (if ok then c.yes else c.no) (c.restore outputs)

theorem Call.passed (call : Call) (held : call.from_.held = noGrants)
    (at_ : call.from_.frame.proc.code[call.from_.frame.pc]? =
      some (.step (.call name types call.args windows) call.yes call.no))
    (prep : prepareCall call.from_.frame.slots call.args windows = .ok (some (inputs,call.parents)))
    (worker : Interleaving.Body p name)
    (cut : Capabilities.callCut call.from_.frame.proc call.from_.frame.pc worker.proc.decl = plainCut) :
    ∃ banks w, Scheduler.step p cfg policy tick world (.active call.from_) =
        .ok (.active (call.enter worker.proc inputs banks),w) ∧ w.memory = world.memory := by
  obtain ⟨bs,w,step,mem⟩ := Interleaving.enterCall (stack := call.from_.stack) (banks := call.from_.banks)
    (saved := call.from_.saved) (cfg := cfg) (policy := policy) (w := world) at_ prep worker.found worker.plain cut
  refine ⟨bs,w,?_,mem⟩
  rw [←held] at step
  simp only [Scheduler.step,Scheduler.visit,enter,back,save,parked,←held]
  exact step

theorem Call.returned {q : CheckedProc} (call : Call) (held : call.from_.held = noGrants)
    (done : q.code[pc]? = some (.ret ok)) :
    ∃ bs, Scheduler.step p cfg policy tick w (.active (stage (call.enter q inputs banks) last pc slots)) =
      .ok (.active (call.resume bs ok slots),w) := by
  unfold stage enter
  simp only [Scheduler.step,Scheduler.visit,Scheduler.active,Scheduler.advanceFrame,Machine.advance,Machine.frame,
    Interleaving.hit done,done,Scheduler.allocation?,bind,Except.bind,pure,Except.pure,save,back,
    Interleaving.rejoin,resume,restore,stage,held]
  cases call.from_.frame.proc.decl.body[call.from_.frame.pc]!.tailCall <;> exact ⟨_,rfl⟩

end Vive.Compiler.Correspondence.Tasks.Calls
