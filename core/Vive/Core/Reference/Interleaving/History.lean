-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Transfers
import Vive.Core.Reference.Interleaving.Descriptors

/-! Project complete executions, including nested worker joins, onto the
    ordinary machine's slot history. No serial memory order is assumed. -/
namespace Vive.Core.Reference.Interleaving.Schedule
open Scheduler (Activation World Task)

private def ordinary : Instr → Bool
  | .step (.bank ..) .. | .step (.protocol ..) .. | .step .choice .. | .step .joinStart .. |
    .step (.alloc ..) .. | .step (.reserve ..) .. | .step (.fromWords ..) .. => false
  | _ => true

def bounds (size : Nat) : Instr → Bool
  | .jump to => to < size
  | .step _ yes no => yes < size && no < size
  | _ => true

def supported (q : CheckedProc) (pc : Nat) :=
  let ins := q.code[pc]!
  bounds q.code.size ins && (match ins with
    | .step .joinStart y n => serialGate q.decl.body[pc]!.totalFork y n
    | _ => ordinary ins)

def Covers (p : Checked) : Prop :=
  ∀ q ∈ p.procs, q.code.size > 0 ∧ ∀ i : Fin q.code.size, supported q i.val = true

instance (p) : Decidable (Covers p) := by unfold Covers; infer_instance

private theorem site {q : CheckedProc} (cover : Covers p) (present : q ∈ p.procs)
    (path : History p policy q start pc slots) :
    ∃ ins, q.code[pc]? = some ins ∧
      (ordinary ins = true ∨ (∃ y n, ins = .step .joinStart y n ∧ serialGate q.decl.body[pc]!.totalFork y n)) := by
  obtain ⟨nonempty,all⟩ := cover q present
  have valid {i : Nat} {x : Instr} (seen : q.code[i]? = some x) : bounds q.code.size x = true := by
    have inside := (Array.getElem?_eq_some_iff.mp seen).1
    simpa [hit seen] using (Bool.and_eq_true_iff.mp (all ⟨i,inside⟩)).1
  have inside : pc < q.code.size := by
    cases path with
    | entry => exact nonempty
    | jump _ seen => simpa [bounds] using valid seen
    | windowRefused _ seen _ => exact of_decide_eq_true (Bool.and_eq_true_iff.mp (valid seen)).2
    | op _ seen _ | call _ seen _ _ _ _ =>
      have both := valid seen
      simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at both
      split <;> first | exact both.1 | exact both.2
  refine ⟨_,getElem?_pos q.code pc inside,?_⟩
  have ok := (all ⟨pc,inside⟩)
  simp only [supported,getElem!_pos q.code pc inside,Bool.and_eq_true] at ok
  split at ok
  · exact .inr ⟨_,_,by assumption,ok.2⟩
  · exact .inl ok.2

inductive Tracks (p : Checked) (policy : RunPolicy) : CheckedProc → Slots → Task → Prop
  | active (now : Current p policy q (entrySlots q args) a.frame a.stack) :
      Tracks p policy q args (.active a)
  | stop (path : ReturnedAt p policy q args s ok) : Tracks p policy q args (.returned (.returned ok s) held banks)
  | fault : Tracks p policy q args (.returned (.fault msg) held banks)
  | pending (current : Current p policy q (entrySlots q args) a.frame a.stack)
      (dispatch : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (launch : (if policy.admitParallel then fork.leftPC else fork.unstarted) = fork.leftPC)
      (left : Machine.findProc p fork.left.name = .ok lp) (right : Machine.findProc p fork.right.name = .ok rp)
      (ls : Tracks p policy lp (gather a.frame.slots fork.left) l)
      (rs : Tracks p policy rp (gather a.frame.slots fork.right) r) :
      Tracks p policy q args (.joining (suspend a fork) fork cut l r)

private theorem ordinary_step {a : Activation}
    (before : Current p policy q (entrySlots q args) a.frame a.stack)
    (ins : a.frame.proc.code[a.frame.pc]? = some op) (plain : ordinary op = true)
    (ran : Scheduler.active p cfg policy a w = .ok (after,v)) : Tracks p policy q args after := by
  unfold Scheduler.active at ran
  dsimp only at ran
  rw [hit ins] at ran
  split at ran <;> try contradiction
  unfold Scheduler.advanceFrame at ran
  dsimp only at ran
  rw [hit ins] at ran
  have noAllocation : Scheduler.allocation? a.frame.proc.decl op = none := by
    unfold Scheduler.allocation?
    split <;> first | contradiction | rfl
  simp only [noAllocation] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  obtain ⟨next,step,observe⟩ := Result.bind_ok ran
  have valid := advance_valid before step
  cases next with
  | stop stop mem =>
    cases observe
    cases stop with
    | fault => exact .fault
    | returned => exact .stop valid
  | next f stack mem =>
    simp only [bind,Except.bind,pure,Except.pure] at observe
    repeat' first | cases observe; exact .active valid | split at observe <;> try contradiction

private theorem gate_step {a : Activation}
    (before : Current p policy q (entrySlots q args) a.frame a.stack)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart yes no))
    (gate : serialGate a.frame.proc.decl.body[a.frame.pc]!.totalFork yes no)
    (ran : Scheduler.active p cfg policy a w = .ok (after,v)) : Tracks p policy q args after := by
  cases allowed : (policy.admitParallel || a.frame.proc.decl.body[a.frame.pc]!.totalFork)
  · obtain ⟨refused,conditional⟩ := Bool.or_eq_false_iff.mp allowed
    simp [Scheduler.active,hit site,conditional,refused,pure,Except.pure] at ran
    obtain ⟨rfl,_⟩ := ran
    obtain ⟨start,parents,path⟩ := before
    exact .active ⟨start,parents,rejected site refused path⟩
  · simp only [Scheduler.active,hit site,← Bool.not_or,allowed,Bool.not_true,Bool.false_eq_true,if_false] at ran
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨fork,ok,more⟩ := Result.bind_ok ran
    obtain ⟨left,takeL,more⟩ := Result.bind_ok more
    obtain ⟨right,takeR,more⟩ := Result.bind_ok more
    obtain ⟨lp,foundL,putL⟩ := Result.bind_ok takeL
    obtain ⟨rp,foundR,putR⟩ := Result.bind_ok takeR
    cases putL
    cases putR
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more
    cases done
    cases site.symm.trans (ParallelReturn.site_calls _ _ _ ok).2.1
    exact .pending before ok (serial_start gate allowed) foundL foundR
      (.active ⟨_,.root,.entry⟩) (.active ⟨_,.root,.entry⟩)

/-- Every actual scheduler transition preserves the complete slot history,
    with any number of simultaneously pending nested joins. -/
theorem Tracks.step (control : Covers p) (present : q ∈ p.procs) (before : Tracks p policy q args t)
    (ran : Scheduler.step p cfg policy tick w t = .ok (after,v)) : Tracks p policy q args after := by
  induction before generalizing tick w after v with
  | stop path => cases ran; exact .stop path
  | fault => cases ran; exact .fault
  | active now =>
    obtain ⟨_,parent,path⟩ := now
    obtain ⟨ins,here,plain|⟨_,_,rfl,total⟩⟩ := site control (parent.inProgram present) path
    · exact ordinary_step ⟨_,parent,path⟩ here plain ran
    · exact gate_step ⟨_,parent,path⟩ here total ran
  | pending past certified allow lf rf left right il ir =>
    rw [Scheduler.step,Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases ran; exact .fault
    · cases ran; exact .fault
    · obtain ⟨held,_,done⟩ := Result.bind_ok ran
      cases done
      cases left with
      | stop left =>
        cases right with
        | stop right =>
          obtain ⟨_,parents,path⟩ := past
          exact .active ⟨_,parents,completed certified allow path lf rf left right⟩
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨_,_⟩,next,done⟩ := Result.bind_ok ran
        cases done
        first
          | exact .pending past certified allow lf rf (il (List.mem_of_find?_eq_some (procedure lf)) next) right
          | exact .pending past certified allow lf rf left (ir (List.mem_of_find?_eq_some (procedure rf)) next)

def run (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (task : Task) (world : World) : List Nat → Result (Task × World)
  | [] => .ok (task,world)
  | tick :: rest => do
    let (t,w) ← Scheduler.step p cfg policy tick world task
    run p cfg policy t w rest

theorem Tracks.run (control : Covers p) (present : q ∈ p.procs) (before : Tracks p policy q args task)
    (ran : Schedule.run p cfg policy task w ticks = .ok (after,v)) : Tracks p policy q args after := by
  induction ticks generalizing task w with
  | nil => cases ran; exact before
  | cons t ts ih =>
    obtain ⟨⟨_,_⟩,step,rest⟩ := Result.bind_ok ran
    exact ih (before.step control present step) rest

def Protected (p : Checked) := Covers p ∧ ∀ q ∈ p.procs, q.code.all (stable p q) = true

instance (p) : Decidable (Protected p) := by unfold Protected; infer_instance

def check (p : Checked) : Except Failure (PLift (Protected p)) := do
  if valid : Protected p then return ⟨valid⟩
  for q in p.procs do
    if q.code.isEmpty then throw ⟨q.decl.name,none,"empty body"⟩
    for pc in [:q.code.size] do
      if !supported q pc then
        throw ⟨q.decl.name,some pc,"scheduler-specific control or an out-of-frame branch"⟩
      if !stable p q q.code[pc]! then
        throw ⟨q.decl.name,some pc,"cannot establish preservation of the incoming view descriptor"⟩
  throw ⟨"",none,"scheduler has unsupported control"⟩

private theorem tracked (resolved : p.findProc? name = some root) (control : Covers p)
    (ran : run p cfg policy (.active {frame := Machine.frame root args, held, banks}) w ticks = .ok (after,v)) :
    Tracks p policy root args after := by
  have present := List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ resolved)
  exact Tracks.run control present (.active ⟨_,.root,.entry⟩) ran

/-- Any active caller or ordinary helper in the top-level task realizes
    its own flow row, including a continuation after a nested dispatch. -/
theorem visited (cert : FrameOccupancy.Composition.Certificate source p name)
    (resolved : p.findProc? name = some root) (control : Covers p)
    (inputs : FrameOccupancy.Composition.Inputs p.records root.decl args)
    (ran : run p cfg policy (.active {frame := Machine.frame root args, held, banks}) w ticks = .ok (.active a,v)) :
    ∃ rows, Check.flowStates source a.frame.proc.decl a.frame.proc.code p.withoutErr (CallFrame.infer p) = .ok rows ∧
      FrameOccupancy.Realizes (rows[a.frame.pc]?.join.getD #[]) a.frame.slots := by
  cases tracked resolved control ran with
  | active now => exact FrameOccupancy.Composition.current cert resolved inputs now

/-- The scheduled entry's ordinary return meets its original ownership
    contract, including all intervening joins and projected calls. -/
theorem returned (cert : FrameOccupancy.Composition.Certificate source p name)
    (resolved : p.findProc? name = some root) (proof : Protected p)
    (inputs : FrameOccupancy.Composition.Inputs p.records root.decl args)
    (ran : run p cfg policy (.active {frame := Machine.frame root args, held, banks}) w ticks =
      .ok (.returned (.returned ok slots) auth last,v)) :
    FrameOccupancy.Composition.Returned root.decl args ok slots ∧
      ∀ i : Fin root.decl.args.length, descriptor root i.val = true → slots[i.val]? = args[i.val]? := by
  cases tracked resolved proof.1 ran with
  | stop done =>
    obtain ⟨_,path,exit⟩ := done
    refine ⟨FrameOccupancy.Composition.atReturn cert resolved inputs path exit,fun i original => ?_⟩
    have bound : i.val < args.size := inputs.arity.symm ▸ i.isLt
    have present := List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ resolved)
    rw [descriptor_kept proof.2 present original path, entrySlots, Array.getElem?_append_left bound]

end Vive.Core.Reference.Interleaving.Schedule
