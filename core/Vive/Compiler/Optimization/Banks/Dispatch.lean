-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler
import Vive.Compiler.Optimization.Banks.Serial
import Vive.Compiler.Optimization.Banks.Schedule

/-! Relate the scheduled source to the interpreter selected after
optimization. If eliminating the last bank instruction selects the
plain machine, check that its reached instructions are ordinary. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
variable {p q : Checked} {a b : CheckedProc} {args : Slots} {grants : Runtime.Service.Grants}
variable {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {mem : Memory}
variable {out : Machine.Stop × Memory}

abbrev scheduled (p : Checked) := p.procs.any Capabilities.usesSchedule

structure Selected (p q : Checked) (root : String) extends Certificate p q root where
  original : scheduled p
  model : scheduled q = false → serial q methods after

def select (p q : Checked) (root : String) (choices : List Worker := []) : Option (Selected p q root) := do
  if h : scheduled p then
    let checked ← inspect p q root choices
    if target : scheduled q = false → serial q checked.methods checked.after then return ⟨checked,h,target⟩
  none

private theorem same_data (pair : Whole methods policy i j before after) : observe data before = observe data after := by
  cases pair.2 with
  | error => rfl
  | tree h => cases h <;> rfl

theorem complete_data (c : Certificate p q root) (arity : args.size = c.before.decl.args.length) :
    Completes p c.before args grants cfg policy mem data out ↔ Completes q c.after args grants cfg policy mem data out :=
  completion (tracks c.linked) (c.initial arity) same_data

private theorem present {x : Core.Result α} : x.toOption = some v ↔ x = .ok v := by
  cases x <;> simp [Except.toOption]

private theorem completion_iff :
    Completes p a args grants cfg policy mem data out ↔
      ∃ n, (Scheduler.execute p a args grants cfg policy n mem).toOption.map data = some out := by
  simp [Completes,Option.map_eq_some,present]

/-- The input contains a scheduling construct. The target executes its
selected interpreter, using the serial machine if the last scheduling
construct disappeared. Both runs terminate with the same slots and memory. -/
theorem Selected.chosen (c : Selected p q root) (arity : args.size = c.before.decl.args.length) :
    Completes p c.before args grants cfg policy mem data out ↔
    if scheduled q then Completes q c.after args grants cfg policy mem data out
    else ∃ fuel, Machine.exec q policy fuel (Machine.frame c.after args) [] mem = .ok out := by
  rw [complete_data c.toCertificate arity]
  split
  · rfl
  · rename_i h
    have allowed := c.model (Bool.eq_false_iff.mpr h)
    simp only [completion_iff,same_serial c.toCertificate allowed,present]

def grantsFor (proc : CheckedProc) := Runtime.Service.Grants.ofEntry proc.decl.capabilities.entry.model

private theorem grants_eq (checked : Body a b scope) : grantsFor a = grantsFor b := by
  simp only [grantsFor,checked.layout.2.2.2.1]

theorem callable_scheduled (use : scheduled p) (permit : Capabilities.checkCallable p = .ok ()) :
    (Scheduler.callable p a args policy fuel mem).toOption =
      (Scheduler.execute p a args (grantsFor a) {} policy fuel mem).toOption.map data := by
  simp only [Scheduler.callable,show p.procs.any Capabilities.usesSchedule = true from use,Capabilities.checkCallableRoot_valid permit,Scheduler.Engine.run,
    Bool.not_true,Bool.false_eq_true,if_false,pure_bind,grantsFor]
  cases Scheduler.execute p a args (Runtime.Service.Grants.ofEntry a.decl.capabilities.entry.model) {} policy fuel mem <;> rfl

private theorem callable_serial (use : scheduled q = false) :
    Scheduler.callable q b args policy fuel mem = Machine.exec q policy fuel (Machine.frame b args) [] mem := by
  simp [Scheduler.callable,show q.procs.any Capabilities.usesSchedule = false from use]

/-- Compare the actual dispatch for a host-callable pair of entries.
The selector and grant checks on both sides are the ones used by the caller. -/
theorem Selected.callable (c : Selected p q root) (arity : args.size = c.before.decl.args.length)
    (original : Capabilities.checkCallable p = .ok ()) (allowed : Capabilities.checkCallable q = .ok ()) :
    (∃ fuel, Scheduler.callable p c.before args policy fuel mem = .ok out) ↔
      ∃ fuel, Scheduler.callable q c.after args policy fuel mem = .ok out := by
  simp only [←present,callable_scheduled c.original original,←completion_iff]
  rw [c.chosen arity]
  split
  · rename_i use
    simp only [completion_iff,callable_scheduled use allowed,grants_eq c.accepted]
  · rename_i h
    simp only [callable_serial (Bool.eq_false_iff.mpr h),present]

end Vive.Compiler.Optimization.Banks
