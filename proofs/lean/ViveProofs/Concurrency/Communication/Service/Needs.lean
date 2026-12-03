-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Options
import ViveProofs.Concurrency.Decisions.Frame

/-! For the public service policy, one finite configuration query
    determines both the result and the availability of an instruction. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Vive.Std (Operation)
open Authority (action resolve)
open Waiting (blocks)

private instance : Inhabited Vive.System.Row := ⟨Vive.System.Row.empty 0⟩

def policy (cfg : RunOptions) : RunPolicy := {maxElements := if cfg.allocation then ({} : RunPolicy).maxElements else 0}

def protocol : Operation → Query
  | .channel _ | .sendWord .. | .recvWord .. => .channel
  | .publication _ => .fixed
  | .transaction _ => .transaction

private def need : Decisions.Question → Query
  | .request .. => .allocator
  | _ => .fixed

def preflight (a : Activation) (m : Memory) :=
  match Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! with
  | some (i,_,_) => Query.bank (a.banks[i]!.bank,a.banks[i]!.next)
  | none => need (Decisions.question a.frame m)

def question (a : Activation) (m : Memory) : Query :=
  match a.frame.proc.code[a.frame.pc]! with
  | .step (.protocol cmd) .. => protocol cmd
  | .step (.bank _) .. | .step .choice .. => .branch
  | .step .joinStart .. => .fixed
  | _ => preflight a m

variable {c d : RunOptions} {a : Activation} {w : World}

private theorem readonly (h : restrict (need k) c = restrict (need k) d) :
    k.answer (policy c) = k.answer (policy d) := by
  cases k <;> try rfl
  have eq := congrArg RunOptions.allocation h
  change c.allocation = d.allocation at eq
  simp only [policy,eq]

private theorem sameDeny (h : restrict (.bank key) c = restrict (.bank key) d) :
    (c.deny == some key) = (d.deny == some key) := by
  have found := congrArg RunOptions.deny h
  apply Bool.eq_iff_iff.mpr
  by_cases x : c.deny = some key <;> by_cases y : d.deny = some key <;> simp [restrict,x,y] at found ⊢

private theorem frame (h : restrict (preflight a w.memory) c = restrict (preflight a w.memory) d) :
    Scheduler.advanceFrame p c (policy c) a w = Scheduler.advanceFrame p d (policy d) a w := by
  cases lookup : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [preflight,lookup] at h
  · have next := Decisions.advance (g := p) (stack := a.stack) (readonly h)
    simp only [Scheduler.advanceFrame,lookup,next]
  · rename_i triple
    obtain ⟨i,_,_⟩ := triple
    have exact_ := congrArg RunOptions.allocation h
    change c.allocation = d.allocation at exact_
    have key := sameDeny h
    simp only [Scheduler.advanceFrame,policy,lookup,exact_,key]

private theorem hasBranch (h : restrict .branch c = restrict .branch d) : c.branch = d.branch := by
  have eq := congrArg RunOptions.branch h
  exact eq

private theorem command {op : Operation} (h : restrict (protocol op) c = restrict (protocol op) d) :
    Scheduler.runProtocol c a w op.model y n = Scheduler.runProtocol d a w op.model y n := by
  cases op <;> cases c <;> cases d <;> simp only [protocol,restrict,RunOptions.mk.injEq,true_and,and_true] at h
  all_goals try {rcases h with ⟨rfl,rfl,rfl⟩; rfl}
  all_goals subst_vars; try rfl

private theorem blocked {op : Operation} (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n))
    (h : restrict (protocol op) c = restrict (protocol op) d) :
    blocks g (action c a) = blocks g (action d a) := by
  simp only [action,site]
  cases op <;> cases c <;> cases d <;> simp only [protocol,restrict,RunOptions.mk.injEq,true_and,and_true] at h
  all_goals try {rcases h with ⟨rfl,rfl,rfl⟩; rfl}
  all_goals subst_vars; try rfl
  cases read : readArg a.frame.slots (.reg ‹Nat›) <;>
    simp only [resolve,read,bind,Except.bind,pure,Except.pure,Except.toOption,Option.map] <;> rfl

private theorem active (h : restrict (question a w.memory) c = restrict (question a w.memory) d) :
    Scheduler.active p c (policy c) a w = Scheduler.active p d (policy d) a w := by
  generalize pc : a.frame.proc.code[a.frame.pc]! = ins
  simp only [question,pc] at h
  simp only [Scheduler.active,pc]
  cases ins <;> try exact frame h
  case step op _ _ =>
    cases op <;> try exact frame h
    case protocol => exact command h
    case bank => simp only [Scheduler.runBank,hasBranch h]
    case choice => rw [hasBranch h]
    case joinStart => rfl

private theorem availability (h : restrict (question a m) c = restrict (question a m) d) :
    blocks g (action c a) = blocks g (action d a) := by
  unfold action
  split
  · rename_i op y n site
    simp only [question,hit site] at h
    simpa [action,site] using blocked (g := g) site h
  · rfl

theorem agrees (h : restrict (question a w.memory) c = restrict (question a w.memory) d) :
    productive p c (policy c) a w = productive p d (policy d) a w := by
  simp only [productive,availability h,active h]

end ViveProofs.Concurrency.Communication.Service
