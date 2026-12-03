-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.State

/-! What a reader can compare across source and target positions.
    Observations include each worker's identity, retained slots, banks,
    grants and arguments suspended across calls and forks. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference

structure Caller where
  procedure : String
  slots : Slots
  args : List Nat
  parents : List (Nat × ByteView)

def caller (c : Machine.Continuation) : Caller :=
  ⟨c.caller.proc.decl.name,c.caller.slots,c.args,c.parents⟩

structure Worker where
  procedure : String
  slots : Slots
  stack : List Caller
  held : Standard.Local
  banks : Array System.Row
  saved : List Scheduler.Saved

def worker (a : Scheduler.Activation) : Worker :=
  ⟨a.frame.proc.decl.name,a.frame.slots,a.stack.map caller,a.held,a.banks,a.saved⟩

inductive Snapshot where
  | active (w : Worker)
  | returned (outcome : Option (Bool × Slots)) (held : Standard.Local) (banks : Array System.Row)
  | joining (parent : Worker) (left right : Parallel.Arm) (cut : Standard.Cut) (l r : Snapshot)

def snapshot : Scheduler.Task → Snapshot
  | .active a => .active (worker a)
  | .returned stop held banks => .returned (Link.outcome stop) held banks
  | .joining a s cut l r => .joining (worker a) s.left s.right cut (snapshot l) (snapshot r)

theorem Stack.callers (h : Stack p ns ks ls) : ks.map caller = ls.map caller := by
  induction h with
  | nil => rfl
  | push yes _ _ ih => simp only [List.map_cons,caller,yes.body.header.2.1,ih]

theorem Activations.worker_eq (h : Activations p ns a b) : worker a = worker b := by
  cases h with | at_ site saved => simp only [worker,site.body.header.2.1,saved.callers]

theorem Tasks.snapshot_eq (h : Tasks p ns l r) : snapshot l = snapshot r := by
  induction h with
  | active pair => exact congrArg Snapshot.active pair.worker_eq
  | ret | fault => rfl
  | joining parent sites _ _ li ri => simp only [snapshot,parent.worker_eq,sites.left,sites.right,li,ri]

/-- The built-in runner computes release epochs for each returned bank.
    Keep these receipts and every protocol's final state. -/
structure Output where
  outcome : Option (Bool × Slots)
  memory : Memory
  held : Standard.Local
  banks : Array System.Row
  protocols : Standard.Shared 3

def output (o : Scheduler.Outcome) : Output :=
  ⟨Link.outcome o.stop,o.memory,o.held,o.banks,o.protocols⟩

theorem Results.projection {α β γ : Type} {x : Result α} {y : Result β} {R : α → β → Prop}
    (h : Results R x y) (f : α → γ) (g : β → γ) (same : ∀ a b, R a b → f a = g b) :
    x.map f = y.map g := by
  cases x <;> cases y <;> first | contradiction | exact congrArg Except.ok (same _ _ h) | exact congrArg Except.error h

end Vive.Compiler.Correspondence.Scheduling
