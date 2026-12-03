-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Full.Completion
import Vive.Core.Reference.Interleaving.Waiting.Fair

/-! Remove exactly the internal waits from the scheduler’s relation
    of productive transitions. A successful instruction that revisits
    its own program counter still counts as an instruction. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Waiting (blocked blocks)
open Authority (selected action)
open Scheduler (visit)
open Vive.Runtime.Service (RunOptions)

def productive (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (a : Activation) (w : World) :=
  if blocks w.protocols (action cfg a) then .error "internal protocol wait" else Scheduler.active p cfg policy a w

theorem selected_turn (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (i : Nat) (t : Task) (w : World) :
    visit (productive p cfg policy) i w t =
      if blocked cfg w.protocols t i then .error "internal protocol wait" else Scheduler.step p cfg policy i w t := by
  unfold blocked Scheduler.step
  induction t generalizing i with
  | active | returned => rfl
  | joining a site cut l r il ir =>
    rw [visit.eq_def,selected.eq_def]
    rw [visit.eq_def (Scheduler.active p cfg policy)]
    induction l using Vive.Compiler.Correspondence.Scheduling.forms <;> induction r using Vive.Compiler.Correspondence.Scheduling.forms
    all_goals dsimp only
    all_goals try rfl
    all_goals by_cases parity : i % 2 = 0 <;> simp only [beq_iff_eq,parity,Bool.false_eq_true,if_true,if_false,il,ir]
    all_goals split <;> rfl

theorem step_iff : visit (productive p cfg policy) i w t = .ok out ↔
    Scheduler.step p cfg policy i w t = .ok out ∧ ¬blocked cfg w.protocols t i := by
  rw [selected_turn]
  split <;> simp_all

def turns (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) : List Nat → Nat
  | [] => 0
  | i::ts =>
    if Vive.Compiler.Correspondence.Scheduling.phase t ≠ .live then 0 else
      match Scheduler.step p cfg policy i w t with
      | .error _ => 0
      | .ok (u,z) => turns p cfg policy u z ts + if blocked cfg w.protocols t i then 0 else 1

end ViveProofs.Concurrency.Communication
