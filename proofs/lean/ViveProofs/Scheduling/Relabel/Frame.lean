-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Relabel

/-! Transport a scheduler instruction when only the procedure labels
    and the dispatch name of the current call differ. -/
namespace ViveProofs.Scheduling.Relabel
open Vive.Core Reference
open Copies (redirect)
variable (b : Relabel) {a : Scheduler.Activation}

theorem allocation (q : CheckedProc) (i : Instr) :
    Scheduler.allocation? (b.proc q).decl (redirect b.name i) = Scheduler.allocation? q.decl i := by
  rw [b.header]
  cases i <;> try rfl
  case step op _ _ => cases op <;> rfl

private theorem callCut (q : CheckedProc) (pc : Nat) (d : CheckedProc) :
    Capabilities.callCut (b.proc q) pc (b.proc d).decl = Capabilities.callCut q pc d.decl := by
  simp [Capabilities.callCut,b.header]

/-- Equal value transitions under a relabeling yield equal scheduler
    transitions, including allocation refusal and grant transfer. -/
theorem advanceFrame (site : (b.proc a.frame.proc).code[a.frame.pc]! = redirect b.name a.frame.proc.code[a.frame.pc]!)
    (move : Machine.advance q policy (b.frame a.frame) (b.stack a.stack) w.memory =
      (Machine.advance p policy a.frame a.stack w.memory).map b.next) :
    Scheduler.advanceFrame q cfg policy (b.leaf a) w = (Scheduler.advanceFrame p cfg policy a w).map b.pair := by
  dsimp only [Scheduler.advanceFrame,leaf]
  rw [show (b.frame a.frame).proc = b.proc a.frame.proc from rfl,
    show (b.frame a.frame).pc = a.frame.pc from rfl,site,b.allocation,stack_length,move]
  cases Machine.advance p policy a.frame a.stack w.memory with
  | error reason =>
    dsimp only [Except.map,bind,Except.bind]
    split <;> first | rfl | (split <;> rfl)
  | ok out =>
    cases out with
    | stop =>
      dsimp only [Except.map,next,bind,Except.bind]
      split <;> first | rfl | (split <;> rfl)
    | next f ks mem =>
      dsimp only [Except.map,bind,Except.bind,next]
      rw [show (b.frame f).proc = b.proc f.proc from rfl,show (b.frame f).slots = f.slots from rfl,
        stack_length,b.callCut,b.header a.frame.proc,b.header f.proc]
      generalize a.frame.proc.code[a.frame.pc]! = ins
      cases ins <;> try rfl
      case ret =>
        cases a.saved with
        | nil => rfl
        | cons prior stack =>
          cases hold : Scheduler.rejoin prior.cut a.held prior.held <;> simp [pure,Except.pure,hold] <;> rfl
      case step op y n =>
        cases op <;> try rfl
        all_goals dsimp only [redirect,Scheduler.allocation?,pure,Except.pure,Proc.slots]
        all_goals repeat' first | rfl | contradiction | split

end ViveProofs.Scheduling.Relabel
