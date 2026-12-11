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

abbrev arguments (b : Bridge p u) (s : Slots) := gatherArgs s b.call.args
abbrev initialSlots (b : Bridge p u) (s : Slots) := entrySlots b.callee.proc (arguments b s)
abbrev afterSlots (b : Bridge p u) (s next : Slots) := restored s b.call.args next

abbrev context (b : Bridge p u) := Typed.context b.caller.view.notes b.caller.proc b.pc
abbrev env (b : Bridge p u) := Typing.env p b.caller.proc.decl b.caller.view.notes.plan

abbrev requestOp (r : Native.FloatingC.Flow.Request) : Op := Op.call r.name [] r.args []

variable {f : Native.FloatingC.Group.Member p u} {r : Native.FloatingC.Flow.Request} {q : CheckedProc}
abbrev contextOf (f : Native.FloatingC.Group.Member p u) (pc : Nat) := Typed.context f.view.notes f.proc pc
abbrev envOf (f : Native.FloatingC.Group.Member p u) := Typing.env p f.proc.decl f.view.notes.plan

theorem application_at (selected : p.findProc? r.name = some q) (call : f.request pc = some r) (before : Here f pc s store) :
    (envOf f).callee r.name = some q.decl ∧ Typing.Application (envOf f) q.decl [] r.args [] ∧
      Typing.Reads (envOf f) (contextOf f pc).frame (requestOp r) ∧ Typed.Realizes (envOf f) (contextOf f pc).frame s := by
  obtain ⟨path, point, named, shape⟩ := before.physical
  obtain ⟨⟨⟨_, decl, app⟩, _⟩, reads⟩ := Typed.local_operands f.view.typed path ((Native.FloatingC.Flow.request_spec call).1)
  have chosen : (envOf f).callee r.name = some q.decl := by
    simp only [envOf, Typing.env, selected]
    rfl
  cases Option.some.inj (decl.symm.trans chosen)
  refine ⟨chosen,app,reads,?_⟩
  simpa only [contextOf, Typed.context, named, Option.getD_some] using shape

theorem inputs_at (selected : p.findProc? r.name = some q) (call : f.request pc = some r) (before : Here f pc s store) :
    FrameOccupancy.Composition.Inputs p.records q.decl (gatherArgs s r.args) := by
  obtain ⟨name, types, reads, ready⟩ := application_at selected call before
  exact ready.arguments types name reads (prepare_empty ..)

theorem returnedBounds (fetch : f.request pc = some r) (here : Here f pc s store) :
    WordNarrow.Frame f.proc (restored s r.args out) :=
  here.narrow.call (Native.FloatingC.Flow.request_spec fetch).1 fun _ away => outside away

theorem resumed_at {ok : Bool} (selected : p.findProc? r.name = some q) (call : f.request pc = some r) (before : Here f pc s store)
    (promised : q.decl.fixedExit q.code → ok)
    (returned : Typed.Parameters p.records q.decl (q.decl.liveOnExit ok) out) :
    AtPhysicalFrame p f.key.1 f.view.notes (Frame f (if ok then r.yes else r.no) (restored s r.args out)) := by
  have src := selected
  have inv := (Native.FloatingC.Flow.request_spec call).1
  have typed := f.view.typed
  obtain ⟨name, types, reads, ready⟩ := application_at selected call before
  have lookup : q ∈ p.procs := List.mem_of_find?_eq_some (by simpa using src)
  have arg := ready.resume (typed.atProc _ lookup).1.1 types name reads (prepare_empty ..) returned
  obtain ⟨path, point, named, _⟩ := before.physical
  have jump : Typing.Next (envOf f) pc (contextOf f pc) (.step (requestOp r) r.yes r.no)
      (if ok then r.yes else r.no) (Typing.advance (envOf f) (contextOf f pc) (requestOp r) ok) :=
    Typed.call_next src promised
  have flow := Typed.flows typed path inv jump
  have seen : Typing.Reached p f.key.1 f.view.notes f.proc (if ok then r.yes else r.no) := .next path inv jump
  obtain ⟨_, _, _, next, hit, _⟩ := Typing.reachable_typed typed seen
  refine ⟨seen, next, hit, ?_⟩
  simpa only [Typed.context, hit, Option.getD_some] using arg.weaken flow.1

theorem application (valid : b.Valid claims) (call : b.Source) (before : Here b.caller b.pc s store) :
    (env b).callee b.call.name = some b.callee.proc.decl ∧ Typing.Application (env b) b.callee.proc.decl [] b.call.args [] ∧
      Typing.Reads (env b) (context b).frame (operation b) ∧ Typed.Realizes (env b) (context b).frame s :=
  application_at valid.selected call before

theorem inputs (valid : b.Valid claims) (call : b.Source) (before : Here b.caller b.pc s store) :
    FrameOccupancy.Composition.Inputs p.records b.callee.proc.decl (arguments b s) :=
  inputs_at valid.selected call before

theorem resumed {k : Nat} (valid : b.Valid claims) (call : b.Source) (before : Here b.caller b.pc s store)
    (end_ : b.callee.proc.code[k]? = some (.ret ok))
    (returned : Typed.Parameters p.records b.callee.proc.decl (b.callee.proc.decl.liveOnExit ok) out) :
    AtPhysicalFrame p b.caller.key.1 b.caller.view.notes (Frame b.caller (b.resume ok) (afterSlots b s out)) :=
  resumed_at valid.selected call before (Typed.returns_promised b.callee.plain end_) returned

end ViveProofs.Renderer.Floating.Group
