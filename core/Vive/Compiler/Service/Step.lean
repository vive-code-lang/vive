-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Query
import Vive.Compiler.Correspondence.Scheduling.Routing

/-! Resolve the query of the worker reached through the scheduler’s
nested fork selector at the specified tick. -/
namespace Vive.Compiler.Service.Launch
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Correspondence
open Scheduling (Branch)

def selected (m : Memory) (i : Nat) : Task → Query
  | .active a => question a m
  | .returned .. => .fixed
  | .joining _ _ _ l r =>
    match Scheduling.turn i l r with
    | .child .left => selected m (i/2) l
    | .child .right => selected m (i/2) r
    | _ => .fixed

/-- A tick's configuration query determines the entire scheduler step,
including a diagnostic or a wait. -/
theorem step_same {w : World} (eq : restrict (selected w.memory i t) c = restrict (selected w.memory i t) d) :
    Scheduler.step p c (policy c admitted) i w t = Scheduler.step p d (policy d admitted) i w t := by
  induction t generalizing i with
  | active => exact active eq
  | returned => rfl
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side <;> simp only [selected,h] at eq
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        exact (Branch.visit (b := b) h).trans ((congrArg (Except.map b.nest) (il eq)).trans (Branch.visit (b := b) h).symm)
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        exact (Branch.visit (b := b) h).trans ((congrArg (Except.map b.nest) (ir eq)).trans (Branch.visit (b := b) h).symm)
    | collect | propagate =>
      induction l using Scheduling.forms <;> induction r using Scheduling.forms <;>
        first | rfl | contradiction

end Vive.Compiler.Service.Launch
