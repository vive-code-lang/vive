-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Frames

/-! # Viewing a native invocation inside the effect network

    The hosted scheduler calls a provider from its caller's frame.
    The wait analysis first enters the callee. Its direct ABI has
    no local slots, so the entered frame contains exactly the
    arguments the scheduler submitted. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles Execution)
open Progress (Resources)

variable {contracts : Effects.Control.Contracts}
variable {p : Checked} {cert : Control.Certificate p name contracts} {a : Activation}

def entered (call : Hosted.Request p a) : Live :=
  ⟨⟨call.callee,0,call.actual⟩,
   ⟨{a.frame with slots := Reference.moveArgs a.frame.slots call.xs},call.xs,call.parents,call.yes,call.no⟩ :: a.stack⟩

theorem callee (req : Hosted.Request p a) : p.procedure req.callee.decl.name = .ok req.callee := named (Hosted.found req.found)

theorem native (req : Hosted.Request p a) : req.callee.decl.nativeLeaf.isSome := by rw [req.native]; rfl

private theorem frame (req : Hosted.Request p a) : Reference.Machine.frame req.callee req.actual = (entered req).frame := by
  have ok := req.abi
  simp only [Reference.Provider.direct,Bool.and_eq_true] at ok
  have empty : req.callee.decl.locals = [] := List.isEmpty_iff.mp ok.1
  simp [Reference.Machine.frame,Reference.entrySlots,entered,empty]

theorem enter (h : Execution cert env w v) (pick : v.actors.lookup who = some (.run (live a)))
    (code : Body p a) (call : Hosted.Request p a) :
    ∃ abstract, Execution cert env abstract (Progress.update v who (.run (entered call))) := by
  have go := h.enter pick code.present code.plain call.site call.prepared (procedure (Hosted.found call.found))
  rw [frame call] at go
  exact go

theorem promised (call : Hosted.Request p a) (h : Execution cert env w v) (cur : v.actors.lookup who = some (.run (entered call))) :
    ∃ c, contracts call.callee.decl = some c := by
  obtain ⟨t,pick,tracks⟩ := h.active cur
  have ok := Control.classified cert.closed h.history pick
  have n : t.active.name = call.callee.decl.name := tracks.current.name
  cases c : contracts call.callee.decl with
  | some => exact ⟨_,rfl⟩
  | none =>
    simp [Control.observe,n,callee call,native call,Control.provider,c,bind,Except.bind] at ok

/-- An immediate invocation can run; a blocking invocation has an
    enabled modeled reply with the same observed label and handles. -/
def Enabled (env : Handles) (resources : Resources) (who : Actor) (call : Hosted.Request p a) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  ∃ c, contracts call.callee.decl = some c ∧
    (c.wait = .immediate ∨ ∃ e result rest, Control.Request env (entered call) c e ∧
      Progress.event resources who e = .ok (result::rest))

theorem unavailable (call : Hosted.Request p a) (code : Body p a) (contract : contracts call.callee.decl = some c)
    (off : ¬Enabled env v.resources who call contracts) : Control.Blocked p env v who (entered call) c contracts := by
  refine ⟨callee call,native call,contract,.inr ⟨rfl,code.callback call⟩,
    fun imm => off ⟨_,contract,.inl imm⟩,?_⟩
  intro e rs ask reply
  cases rs with
  | nil => rfl
  | cons val rest => exact (off ⟨_,contract,.inr ⟨e,val,rest,ask,reply⟩⟩).elim

end ViveProofs.Concurrency.Blocking
