-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Dispatch
import Vive.Compiler.Optimization

/-! Use the same engine selector as the callable Reference entry.
Observe each completed return or refusal with all public slots and
the final memory. A fault retains the memory after unwind. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference
open FrameOccupancy.Composition (Inputs)
open Banks (scheduled grantsFor)
variable {p q : Checked} {a b : CheckedProc} {args : Slots} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {mem : Memory}

abbrev StepResult := Machine.Stop × Memory
abbrev Reply := Option (Bool × List (Option Value)) × Memory

def response (n : Nat) (out : StepResult) : Reply := (observed n out.1,out.2)

/-- The capability check used at dispatch, before any instruction. -/
def gate (p : Checked) : Result Unit := if scheduled p then Capabilities.checkCallable p else .ok ()

/-- Execute the model chosen by the graph. This also exposes the
execution with declared grants for entries with service capabilities. -/
def dispatch (p : Checked) (a : CheckedProc) (args : Slots) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (mem : Memory) (fuel : Nat) : Result StepResult :=
  if scheduled p then (Scheduler.execute p a args (grantsFor a) cfg policy fuel mem).map Banks.data
  else Machine.exec p policy fuel (Machine.frame a args) [] mem

theorem invoke (gate_ : gate p = .ok ()) :
    Scheduler.callable p a args policy fuel mem = dispatch p a args {} policy mem fuel := by
  unfold gate at gate_
  unfold Scheduler.callable dispatch
  cases h : p.procs.any Capabilities.usesSchedule <;> simp [scheduled,h] at gate_ ⊢
  rw [gate_]
  simp only [grantsFor,pure_bind]
  cases Scheduler.execute p a args _ {} policy fuel mem <;> rfl

theorem reject (denied : gate p = .error why) : Scheduler.callable p a args policy fuel mem = .error why := by
  unfold gate at denied
  split at denied <;> try contradiction
  rename_i uses
  change p.procs.any Capabilities.usesSchedule = true at uses
  simp [Scheduler.callable,uses,denied,bind,Except.bind,pure,Except.pure]

abbrev Reached (run : Nat → Result StepResult) (out : StepResult) := ∃ fuel, run fuel = .ok out

def Gives (run : Nat → Result StepResult) (arity : Nat) (out : Reply) :=
  ∃ finish, Reached run finish ∧ response arity finish = out

def Runs (p : Checked) (a : CheckedProc) (args : Slots) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (mem : Memory) := Gives (dispatch p a args cfg policy mem) a.decl.args.length

def Calls (p : Checked) (a : CheckedProc) (args : Slots) (policy : RunPolicy) (mem : Memory) :=
  Gives (fun n => Scheduler.callable p a args policy n mem) a.decl.args.length

theorem allowed (h : gate p = .ok ()) : Calls p a args policy mem = Runs p a args {} policy mem := by
  simp only [Calls,Runs,invoke h]

def Pair (p q : Checked) (a b : CheckedProc) :=
  ∀ args, Inputs p.records a.decl args → ∀ cfg policy mem out, Runs p a args cfg policy mem out ↔ Runs q b args cfg policy mem out

inductive Method where
  | serial | clock | banks | projected

structure Certificate (p q : Checked) (root : String) where
  before : CheckedProc
  after : CheckedProc
  source : p.findProc? root = some before
  target : q.findProc? root = some after
  method : Method
  picked : Pair p q before after

theorem Certificate.run (c : Certificate p q root) (h : Inputs p.records c.before.decl args) :
    Runs p c.before args cfg policy mem out ↔ Runs q c.after args cfg policy mem out :=
  c.picked _ h _ _ _ _

theorem Certificate.callable (c : Certificate p q root) (h : Inputs p.records c.before.decl args)
    (source : gate p = .ok ()) (target : gate q = .ok ()) :
    Calls p c.before args policy mem out ↔ Calls q c.after args policy mem out := by
  rw [allowed source,allowed target]
  exact c.run h

end Vive.Compiler.Optimization.Selected
