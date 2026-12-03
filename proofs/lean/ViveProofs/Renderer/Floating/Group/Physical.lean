-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Routes

/-!
# Physical control-flow typing across an ordinary call

The typed site and physical caller frame give the full callee
input shape before the transfer. At a return, the live-on-exit
parameters of the target establish the caller's resumed shape
through the exact positional writeback and control-flow join.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store)
open Native.FloatingC.Group (Bridge)
open Reference.SlotTransfer
open FrameOccupancy.Composition (Inputs)
open Arithmetic (AtPhysicalFrame)

variable {p : Checked} {u : Vive.C.TranslationUnit} {b : Bridge p u}
variable {claims : List Transfers.Formal} {pc : Nat} {s : Slots} {store : Store}

abbrev operation (b : Bridge p u) : Op := Op.call b.call.name [] b.call.args []

theorem site (read : b.Source) : b.caller.proc.code[b.pc]? = some (.step (operation b) b.call.yes b.call.no) :=
  (Native.FloatingC.Flow.request_spec read).1

theorem target (read : b.Source) : b.caller.worker.fetch (Vive.C.label b.pc) = some (.call b.call.site) :=
  (Native.FloatingC.Flow.request_spec read).2

abbrev arguments (b : Bridge p u) (s : Slots) := actuals s b.call.args
abbrev initialSlots (b : Bridge p u) (s : Slots) := entrySlots b.callee.proc (arguments b s)
abbrev afterSlots (b : Bridge p u) (s next : Slots) := restored s b.call.args next

abbrev context (b : Bridge p u) := Typed.context b.caller.view.notes b.caller.proc b.pc
abbrev env (b : Bridge p u) := Typing.env p b.caller.proc.decl b.caller.view.notes.plan

theorem application (valid : b.Valid claims) (call : b.Source) (before : Here b.caller b.pc s store) :
    (env b).callee b.call.name = some b.callee.proc.decl ∧ Typing.Application (env b) b.callee.proc.decl [] b.call.args [] ∧
      Typing.Reads (env b) (context b).frame (operation b) ∧ Typed.Realizes (env b) (context b).frame s := by
  obtain ⟨path, point, named, shape⟩ := before.physical
  obtain ⟨⟨⟨_, decl, app⟩, _⟩, reads⟩ := Typed.local_operands b.caller.view.typed path (site call)
  have chosen : (env b).callee b.call.name = some b.callee.proc.decl := by
    simp only [env, Typing.env, valid.selected]
    rfl
  cases Option.some.inj (decl.symm.trans chosen)
  refine ⟨chosen,app,reads,?_⟩
  simpa only [context, Typed.context, named, Option.getD_some] using shape

theorem inputs (valid : b.Valid claims) (call : b.Source) (before : Here b.caller b.pc s store) :
    FrameOccupancy.Composition.Inputs p.records b.callee.proc.decl (arguments b s) := by
  obtain ⟨name, types, reads, ready⟩ := application valid call before
  exact ready.arguments types name reads SlotTransfer.prepare

theorem resumed {k : Nat} (valid : b.Valid claims) (call : b.Source) (before : Here b.caller b.pc s store)
    (end_ : b.callee.proc.code[k]? = some (.ret ok))
    (returned : Typed.Parameters p.records b.callee.proc.decl (b.callee.proc.decl.liveOnExit ok) out) :
    AtPhysicalFrame p b.caller.key.1 b.caller.view.notes (Frame b.caller (b.resume ok) (afterSlots b s out)) := by
  have src := valid.selected
  have inv := site call
  have typed := b.caller.view.typed
  obtain ⟨name, types, reads, ready⟩ := application valid call before
  have lookup : b.callee.proc ∈ p.procs := List.mem_of_find?_eq_some (by simpa using src)
  have arg := ready.resume (typed.atProc _ lookup).1.1 types name reads SlotTransfer.prepare returned
  obtain ⟨path, point, named, _⟩ := before.physical
  have jump : Typing.Next (env b) b.pc (context b) (.step (operation b) b.call.yes b.call.no)
      (b.resume ok) (Typing.advance (env b) (context b) (operation b) ok) :=
    Typed.call_next src (Typed.returns_promised b.callee.plain end_)
  have flow := Typed.flows typed path inv jump
  have seen : Typing.Reached p b.caller.key.1 b.caller.view.notes b.caller.proc (b.resume ok) := .next path inv jump
  obtain ⟨_, _, _, next, hit, _⟩ := Typing.reachable_typed typed seen
  refine ⟨seen, next, hit, ?_⟩
  simpa only [Typed.context, hit, Option.getD_some] using arg.weaken flow.1

end ViveProofs.Renderer.Floating.Group
