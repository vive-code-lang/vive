-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Machine

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference
open Relabel

namespace Projection
variable (b : Projection copies original) {a : Scheduler.Activation}

private theorem allocation (decl : Proc) (ins : Instr) :
    Scheduler.allocation? {decl with name := k} (redirect f ins) = Scheduler.allocation? decl ins := by
  cases ins <;> try rfl
  case step op y n => cases op <;> rfl

private theorem callCut (q : CheckedProc) (pc : Nat) (d : CheckedProc) :
    Capabilities.callCut (b.proc q) pc (b.proc d).decl = Capabilities.callCut q pc d.decl := by
  simp [Capabilities.callCut,b.header]

set_option maxHeartbeats 2000000 in
theorem advanceFrame (loc : a.frame.proc ∈ copies.procs)
    (run : Scheduler.advanceFrame copies cfg policy a w = .ok out) :
    Scheduler.advanceFrame original cfg policy (b.leaf a) w = .ok (b.pair out) := by
  have alloc (i : Instr) : Scheduler.allocation? (b.proc a.frame.proc).decl (redirect b.name i) =
      Scheduler.allocation? a.frame.proc.decl i := by rw [b.header,allocation]
  simp only [Scheduler.advanceFrame,leaf,show (b.frame a.frame).proc = b.proc a.frame.proc from rfl,
    show (b.frame a.frame).pc = a.frame.pc from rfl,b.fetched loc,alloc,stack_length] at run ⊢
  cases step : Machine.advance copies policy a.frame a.stack w.memory with
  | error e =>
    simp only [step,bind,Except.bind] at run
    split at run <;> try contradiction
    rename_i i n ac h
    simp only [h]
    split at run <;> try contradiction
    rename_i yes
    simp only [yes,↓reduceIte]
    cases run; rfl
  | ok v =>
    have other := b.machine loc step
    simp only [step,other,bind,Except.bind] at run ⊢
    change _ = (Except.ok out : Result _).map b.pair
    rw [←run]
    cases v with
    | stop stop mem => split <;> first | rfl | (split <;> rfl)
    | next f ks mem =>
      simp only [next,show (b.frame f).proc = b.proc f.proc from rfl,show (b.frame f).slots = f.slots from rfl,
        stack_length,b.callCut,b.header]
      generalize a.frame.proc.code[a.frame.pc]! = ins
      cases ins <;> try rfl
      case ret =>
        cases a.saved with
        | nil => rfl
        | cons prior stack =>
          cases hold : Scheduler.rejoin prior.cut a.held prior.held <;> simp [pure,Except.pure,hold] <;> rfl
      case step op y n =>
        cases op <;> try rfl
        all_goals simp only [redirect,Scheduler.allocation?,pure,Except.pure,Capabilities.callCut,b.header]
        all_goals repeat' first | rfl | contradiction | split

end Projection

end ViveProofs.Scheduling.Copies
