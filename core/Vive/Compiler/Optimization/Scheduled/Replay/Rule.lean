-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Access
import Vive.Compiler.Optimization.Scheduled.Support

/-! Check public projections at return, the arms of a fork, and
replacement of a checked access helper with a primitive. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference
open Correspondence.Scheduling (metadata)

abbrev Visible (m : Hidden) (n : Nat) := ∀ i : Fin n, m.visible i.val

abbrev Workers (names : Scheduled.Names) (site : Parallel.Site) :=
  (site.left.name,site.left.slots.length) ∈ names.entries ∧ (site.right.name,site.right.slots.length) ∈ names.entries

def Fork (names : Scheduled.Names) (a b : CheckedProc) (pc : Nat) :=
  match Parallel.site a pc,Parallel.site b pc with
  | .ok s,.ok t =>
    s = t ∧ (metadata a pc).totalFork = (metadata b pc).totalFork ∧
      (metadata a s.gate).grantCut = (metadata b s.gate).grantCut ∧ Workers names s
  | _,_ => False

instance : Decidable (Fork names a b pc) := by unfold Fork; split <;> infer_instance

def Change (p : Checked) (names : Scheduled.Names) (a b : CheckedProc) (pc : Nat) (m : Hidden) (i j : Instr) : Prop :=
  match i,j with
  | .ret l,.ret r => l = r ∧ Visible m a.decl.args.length
  | .step .joinStart ..,_ => m = [] ∧ i = j ∧ Fork names a b pc
  | .step (.call name _ xs []) y n,.step op y' n' =>
    m = [] ∧ y = y' ∧ n = n' ∧ Banks.scalar op ∧ (access? p a pc name xs op).isSome
  | _,_ => False

instance : Decidable (Change p names a b pc m i j) := by unfold Change; split <;> infer_instance

end Vive.Compiler.Optimization.Scheduled.Replay
