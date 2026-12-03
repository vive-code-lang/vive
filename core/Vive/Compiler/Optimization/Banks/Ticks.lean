-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Retire
import Vive.Core.Reference.Refusal

/-! Identify the scheduler tick of an isolated activation with the
actual branch, word operation or bank transfer at its current site. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}

theorem active_tick : tick p cfg policy i (state a pc s held ls w) =
    (Scheduler.active p cfg policy (atFrame a pc s held ls) w).toOption := rfl

theorem ret_tick {a : CheckedProc} (site : a.code[pc]? = some (.ret flag)) :
    tick p cfg policy i (state a pc s held ls w) = some (.returned (.returned flag s) held ls,w) := by
  simp [active_tick,atFrame,Context.root,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,pure,Except.pure,bind,Except.bind,Except.toOption]

theorem jump_tick (site : a.proc.code[pc]? = some (.jump y)) :
    tick p cfg policy i (state a pc s held ls w) = state a y s held ls w := by
  rw [active_tick]
  simp [state,atFrame,Scheduler.active,hit site,Scheduler.advanceFrame,Machine.advance,site,pure,Except.pure,bind,Except.bind,Except.toOption]

theorem choice_tick (site : a.proc.code[pc]? = some (.step .choice y n)) :
    tick p cfg policy i (state a pc s held ls w) = state a (if cfg.branch then y else n) s held ls w := by
  rw [active_tick]
  simp [state,atFrame,Scheduler.active,hit site,pure,Except.pure,Except.toOption]

theorem plain_tick (site : a.proc.code[pc]? = some (.step op y n)) (simple : scalar op) :
    tick p cfg policy i (state a pc s held ls w) =
      (runOp policy s w.memory op).toOption.bind fun e => state a (if e.ok then y else n) e.slots held (changes a.proc ls op) {w with memory := e.mem} := by
  unfold scalar at simple
  split at simple
  · exact drop_step site
  have same : changes a.proc ls op = ls := by
    cases op <;> first | rfl | contradiction
  rw [same]
  let act := atFrame a pc s held ls
  have step_ := BankLifetime.step_ordinary (a := act) (p := p) (cfg := cfg) (policy := policy) (w := w) simple site
  rw [active_tick,step_]
  simp only [act,atFrame]
  cases runOp policy s w.memory op <;> rfl

def write (s : Slots) (i : Nat) (v : UInt64) := s.set! i (some (.word v))

theorem set_tick (site : a.proc.code[pc]? = some (.step (.set d x) y n)) :
    tick p cfg policy i (state a pc s held ls w) =
      (readArg s x).toOption.bind fun v => state a y (write s d v) held ls w := by
  rw [plain_tick site rfl]
  simp only [runOp]
  cases readArg s x <;> rfl

theorem save_tick (site : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n)) (inside : k < ls.size)
    (width : s.size = ls.size) :
    tick p cfg policy i (state a pc s held ls w) =
      (readArg s x).toOption.bind fun v => state a y s held (afterSave s ls k v) w := by
  let act := atFrame a pc s held ls
  have step_ := saved (a := act) (p := p) (cfg := cfg) (policy := policy) (w := w) site inside width
  rw [active_tick,step_]
  simp only [act,atFrame]
  cases (readArg s x).toOption <;> rfl

theorem pop_tick (site : a.proc.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (found : (keys ls)[k]? = some v) (inside : d < ls.size) :
    tick p cfg policy i (state a pc s held ls w) =
      match v.saved with
      | [] => state a n s held (physical s ls).toArray w
      | w' :: _ => state a y (write s d w') held (restored s ls d k w') w := by
  let act := atFrame a pc s held ls
  have step_ := popped (a := act) (p := p) (cfg := cfg) (policy := policy) (w := w) site found inside
  rw [active_tick,step_]
  unfold popState
  cases v.saved <;> rfl

def changed (a : CheckedProc) (rows : Rows) : Instr → Rows
  | .step op .. => Banks.changes a rows op
  | _ => rows

theorem unchanged : keys (changed a.proc ls ins) = keys ls := by
  cases ins <;> first | rfl | exact Banks.changes_keeps

theorem ordinary_tick (site : a.proc.code[pc]? = some ins) (ord : ordinaryInstruction ins) :
    tick p cfg policy i (state a pc s held ls w) =
      (perform ins policy s w.memory).toOption.bind fun e => state a e.pc e.slots held (changed a.proc ls ins) {w with memory := e.mem} := by
  cases ins with
  | ret _ | fault => contradiction
  | jump k => exact Banks.jump_tick site
  | step op y n =>
    rw [Banks.plain_tick site ord]
    simp only [perform]
    cases runOp policy s w.memory op <;> rfl

end Vive.Compiler.Optimization.Banks
