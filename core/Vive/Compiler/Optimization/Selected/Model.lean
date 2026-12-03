-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Dispatch
import Vive.Compiler.Optimization
import Vive.Core.Reference.Provider.Calls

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

/-- Permission from the worker table before any further call analysis.
Native checks this on the graph of the issued workers. -/
abbrev directGate := Capabilities.checkCallable

/-- A public Reference call starts with the selected, linked graph. -/
def gate (p : Checked) (name : String) : Result Unit := if scheduled p then Capabilities.checkCallableRoot p name else .ok ()

private def usesProtocol (proc : CheckedProc) := proc.decl.capabilities.used || proc.code.any (fun ins => ins matches .step (.protocol _) ..)

private theorem ordinary (plain : scheduled p = false) : directGate p = .ok () := by
  have no : p.procs.any usesProtocol = false := by
    apply List.any_eq_false.mpr
    intro proc member
    have unused := List.any_eq_false.mp plain _ member
    simp only [Capabilities.usesSchedule,Bool.not_eq_true,Bool.or_eq_false_iff,←Array.any_toList,List.any_eq_false] at unused
    simp only [usesProtocol,Bool.not_eq_true,Bool.or_eq_false_iff,←Array.any_toList,List.any_eq_false]
    refine ⟨unused.1,fun ins hit => ?_⟩
    have quiet := unused.2 ins hit
    split
    · contradiction
    · rfl
  change (if p.procs.any usesProtocol then Except.error _ else .ok ()) = .ok ()
  simp [no]

theorem public_gate : gate p name = Capabilities.checkCallableRoot p name := by
  unfold gate
  split
  · rfl
  · rename_i plain
    exact (Capabilities.checkCallableRoot_valid (ordinary (Bool.eq_false_iff.mpr plain))).symm

/-- Compare both Reference checks with the native preflight on the prepared workers.
Equality includes the exact diagnostic on rejection. -/
abbrev Preflights (before after native : Result Unit) := before = native ∧ after = native

private instance : DecidableEq (Result Unit) := fun a b => by
  cases a <;> cases b <;> simp <;> infer_instance

def preflights? (before after native : Result Unit) : Option (PLift (Preflights before after native)) :=
  if h : Preflights before after native then some ⟨h⟩ else none

abbrev GateAgreement (p q : Checked) (name : String) := Preflights (gate p name) (gate q name) (directGate q)

/-- Execute the model chosen by the graph. This also exposes the
execution with declared grants for entries with service capabilities. -/
def dispatch (p : Checked) (a : CheckedProc) (args : Slots) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (mem : Memory) (fuel : Nat) : Result StepResult :=
  if scheduled p then (Scheduler.execute p a args (grantsFor a) cfg policy fuel mem).map Banks.data
  else Machine.exec p policy fuel (Machine.frame a args) [] mem

theorem invoke (gate_ : gate p a.decl.name = .ok ()) :
    Scheduler.callable p a args policy fuel mem = dispatch p a args {} policy mem fuel := by
  unfold gate at gate_
  unfold Scheduler.callable dispatch
  cases h : p.procs.any Capabilities.usesSchedule <;> simp [scheduled,h] at gate_ ⊢
  rw [gate_]
  simp only [grantsFor,pure_bind]
  cases Scheduler.execute p a args _ {} policy fuel mem <;> rfl

theorem reject (denied : gate p a.decl.name = .error why) : Scheduler.callable p a args policy fuel mem = .error why := by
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

theorem allowed (h : gate p a.decl.name = .ok ()) : Calls p a args policy mem = Runs p a args {} policy mem := by
  simp only [Calls,Runs,invoke h]

/-- An observation here is either a rejection before the first instruction,
or the completed response of the admitted call. -/
inductive Observation where
  | denied (why : String)
  | completed (reply : Reply)

def Public (preflight : Result Unit) (completed : Reply → Prop) : Observation → Prop
  | .denied why => preflight = .error why
  | .completed reply => preflight = .ok () ∧ completed reply

theorem public_call (found : p.findProc? name = some a) :
    Public (gate p name) (Calls p a args policy mem) obs ↔ Public (gate p name) (Runs p a args {} policy mem) obs := by
  cases obs with
  | denied => rfl
  | completed reply =>
    by_cases ready : gate p name = .ok ()
    · have permitted : gate p a.decl.name = .ok () := by rw [Provider.Calls.name_of found]; exact ready
      rw [allowed permitted]
    · simp [Public,ready]

theorem denied_call (found : p.findProc? name = some a) (denied : Public (gate p name) (Calls p a args policy mem) (.denied why)) :
    Scheduler.callable p a args policy fuel mem = .error why := by
  apply reject
  rw [Provider.Calls.name_of found]
  exact denied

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
    (source : gate p c.before.decl.name = .ok ()) (target : gate q c.after.decl.name = .ok ()) :
    Calls p c.before args policy mem out ↔ Calls q c.after args policy mem out := by
  rw [allowed source,allowed target]
  exact c.run h

end Vive.Compiler.Optimization.Selected
