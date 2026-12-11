-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Relabel.Projection

/-! Transport a frame instruction across procedure renaming and
    changes to the protocol store. -/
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

private theorem preflight {request : Option (Nat × Nat × Bool)} {deny : Nat → Bool → Bool}
    {left right : Nat → α} {rest next : Result α} {f : α → α}
    (stays : ∀ n, right n = f (left n)) (moves : next = rest.map f) :
    (do
      if let some (i,n,issue) := request then
        if deny i issue then return right n
      next : Result α) =
    (do
      if let some (i,n,issue) := request then
        if deny i issue then return left n
      rest : Result α).map f := by
  split <;> first | exact moves | split
  · rw [stays]; rfl
  · exact moves

/-- When the value machine commutes with a procedure and memory map,
    so does the scheduler frame. The protocol store is independent. -/
theorem advanceMap (memory : Memory → Memory) (store : Vive.Standard.Shared 3 → Vive.Standard.Shared 3)
    (site : (b.proc a.frame.proc).code[a.frame.pc]! = redirect b.name a.frame.proc.code[a.frame.pc]!)
    (move : Machine.advance q policy (b.frame a.frame) (b.stack a.stack) (memory w.memory) =
      (Machine.advance p policy a.frame a.stack w.memory).map (b.nextWith memory)) :
    Scheduler.advanceFrame q cfg policy (b.leaf a) {w with memory := memory w.memory,protocols := store w.protocols} =
      (Scheduler.advanceFrame p cfg policy a w).map (fun (t,v) =>
        (b.task t,{v with memory := memory v.memory,protocols := store v.protocols})) := by
  dsimp only [Scheduler.advanceFrame,leaf]
  rw [show (b.frame a.frame).proc = b.proc a.frame.proc from rfl,
    show (b.frame a.frame).pc = a.frame.pc from rfl,site,b.allocation,stack_length,move]
  apply preflight
  · intro n; rfl
  cases Machine.advance p policy a.frame a.stack w.memory with
  | error reason => rfl
  | ok out =>
    cases out with
    | stop => rfl
    | next f ks mem =>
      dsimp only [Except.map,bind,Except.bind,nextWith]
      rw [show (b.frame f).proc = b.proc f.proc from rfl,show (b.frame f).slots = f.slots from rfl,
        stack_length,b.callCut,b.header a.frame.proc,b.header f.proc]
      generalize a.frame.proc.code[a.frame.pc]! = ins
      cases ins <;> try rfl
      case ret =>
        dsimp only [redirect,Scheduler.allocation?,pure,Except.pure]
        cases a.saved with
        | nil => rfl
        | cons prior stack =>
          cases hold : Scheduler.rejoin prior.cut a.held prior.held <;> simp only [pure,Except.pure,hold] <;> rfl
      case step op y n =>
        cases op <;> try rfl
        all_goals dsimp only [redirect,Scheduler.allocation?,pure,Except.pure,Proc.slots]
        all_goals repeat' first | rfl | contradiction | split

/-- Equal value transitions under a relabeling yield equal scheduler
    transitions, including allocation refusal and grant transfer. -/
theorem advanceFrame (site : (b.proc a.frame.proc).code[a.frame.pc]! = redirect b.name a.frame.proc.code[a.frame.pc]!)
    (move : Machine.advance q policy (b.frame a.frame) (b.stack a.stack) w.memory =
      (Machine.advance p policy a.frame a.stack w.memory).map b.next) :
    Scheduler.advanceFrame q cfg policy (b.leaf a) w = (Scheduler.advanceFrame p cfg policy a w).map b.pair := by
  exact b.advanceMap id id site move

end ViveProofs.Scheduling.Relabel
