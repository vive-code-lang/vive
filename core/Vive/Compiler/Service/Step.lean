-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Query
import Vive.Compiler.Service.Launch
import Vive.Core.Reference.Policy.Frame
import Vive.Compiler.Correspondence.Scheduling.Routing

/-! Determine the launch decisions read by one active instruction,
    then follow the scheduler’s nested fork selector to that worker. -/
namespace Vive.Compiler.Service.Launch
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Correspondence
open Scheduling (Branch)
open Vive.Std (Operation)

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

def protocol : Operation → Query
  | .channel (.send ..) | .channel (.recv ..) | .sendWord .. | .recvWord .. => .channel
  | .transaction .poll => .cancel
  | .transaction (.invoke .submit) => .submit
  | _ => .fixed

private def need : Policy.Question → Query
  | .request .. => .allocator
  | _ => .fixed

def preflight (a : Activation) (m : Memory) :=
  match Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! with
  | some (i,_,_) => Query.bank (a.banks[i]!.bank,a.banks[i]!.next)
  | none => need (Policy.question a.frame m)

def question (a : Activation) (m : Memory) : Query :=
  match a.frame.proc.code[a.frame.pc]! with
  | .step (.protocol cmd) .. => protocol cmd
  | .step (.bank _) .. | .step .choice .. => .branch
  | .step .joinStart .. => .fixed
  | _ => preflight a m

variable {c d : RunOptions} {a : Activation} {w : World}

private theorem readonly (h : (need k).read c = (need k).read d) :
    k.answer (policy c admitted) = k.answer (policy d admitted) := by
  cases k <;> try rfl
  have eq : c.allocation = d.allocation := (List.cons.inj h).1
  simp only [policy,eq]

private theorem frame (h : (preflight a w.memory).read c = (preflight a w.memory).read d) :
    Scheduler.advanceFrame p c (policy c admitted) a w = Scheduler.advanceFrame p d (policy d admitted) a w := by
  cases lookup : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [preflight,lookup] at h
  · have next := Policy.advance (g := p) (stack := a.stack) (readonly (admitted := admitted) h)
    dsimp only [Scheduler.advanceFrame]
    rw [lookup,next]
  · rename_i triple
    obtain ⟨i,_,_⟩ := triple
    obtain ⟨exact_,key⟩ := Query.bank_agrees h
    dsimp only [Scheduler.advanceFrame]
    rw [lookup]
    dsimp only [Scheduler.allocationDenied,Scheduler.deniesAllocation,policy]
    rw [key,exact_]

private theorem hasBranch (h : Query.branch.read c = Query.branch.read d) : c.branch = d.branch :=
  (List.cons.inj h).1

/-- Agreement on the queried flags fixes the entire protocol effect.
    Both the scheduler and the wait detector observe this effect. -/
theorem effect_agrees {op : Operation} (h : (protocol op).read c = (protocol op).read d)
    (held : Standard.Local) (state : Standard.Shared 3) :
    (Standard.runtime 1 Standard.ticket).prim op.model held state c.event =
      (Standard.runtime 1 Standard.ticket).prim op.model held state d.event := by
  cases op
  case' channel action => cases action
  case' transaction cmd =>
    cases cmd
    case' invoke action => cases action
  all_goals cases c; cases d
  all_goals simp only [protocol,Query.read,Query.tests,List.map_cons,List.map_nil,Test.response,Flag.read,List.cons.injEq,and_true] at h
  all_goals try obtain ⟨rfl,rfl⟩ := h
  all_goals subst_vars; try rfl
  all_goals rcases held with ⟨base,pub,_ | ⟨_ | _⟩⟩ <;> rfl

private theorem command {op : Operation} (h : (protocol op).read c = (protocol op).read d) :
    Scheduler.runProtocol c a w op.model y n = Scheduler.runProtocol d a w op.model y n := by
  cases op
  case sendWord | recvWord =>
    have eq : c.channelIO = d.channelIO := (List.cons.inj h).1
    cases c; cases d; cases eq; rfl
  all_goals
    have eq := effect_agrees h (([],a.held.1.2),a.held.2) w.protocols
    simp only [Scheduler.runProtocol,Vive.Std.ProtocolOp.model,pure,Except.pure,bind,Except.bind] at eq ⊢
    rw [eq]

theorem active (h : (question a w.memory).read c = (question a w.memory).read d) :
    Scheduler.active p c (policy c admitted) a w = Scheduler.active p d (policy d admitted) a w := by
  generalize pc : a.frame.proc.code[a.frame.pc]! = ins
  dsimp only [question] at h
  dsimp only [Scheduler.active]
  rw [pc] at h ⊢
  cases ins <;> try exact frame h
  case step op _ _ =>
    cases op <;> try exact frame h
    case protocol => exact command h
    case bank => simp only [Scheduler.runBank,hasBranch h]
    case choice => rw [hasBranch h]
    case joinStart => rfl

def selected (m : Memory) (i : Nat) : Task → Query
  | .active a => question a m
  | .returned .. => .fixed
  | .joining _ _ _ l r =>
    match Scheduling.turn i l r with
    | .child .left => selected m (i/2) l
    | .child .right => selected m (i/2) r
    | _ => .fixed

/-- A tick's configuration query determines the entire scheduler step,
including a diagnostic or a wait. -/
theorem step_same {w : World} (eq : (selected w.memory i t).read c = (selected w.memory i t).read d) :
    Scheduler.step p c (policy c admitted) i w t = Scheduler.step p d (policy d admitted) i w t := by
  induction t generalizing i with
  | active => exact active eq
  | returned => rfl
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side <;> simp only [selected,h] at eq
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        exact (Branch.visit (b := b) h).trans ((congrArg (Except.map b.nest) (il eq)).trans (Branch.visit (b := b) h).symm)
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        exact (Branch.visit (b := b) h).trans ((congrArg (Except.map b.nest) (ir eq)).trans (Branch.visit (b := b) h).symm)
    | collect | propagate =>
      induction l using Scheduling.forms <;> induction r using Scheduling.forms <;>
        first | rfl | contradiction

end Vive.Compiler.Service.Launch
