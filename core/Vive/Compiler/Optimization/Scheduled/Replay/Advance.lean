-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Leaf
import Vive.Compiler.Optimization.Scheduled.Replay.Nest
import Vive.Compiler.Optimization.Scheduled.Replay.Rejoin

/-! An arbitrary prepared scheduler visit expands within the same
selected source arm and preserves the world at the next boundary. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Banks (parked)
open Correspondence.Scheduling (turn Branch)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}

theorem Tree.advance (pair : Tree p policy names width x y) (links : Linked p q names)
    (ready : Support p policy names (some (x,w))) : MatchStep p q cfg policy names width i x y w := by
  induction pair generalizing i w with
  | active path live => exact leaf path live links ready
  | done slots banks => exact single (.next (.done slots banks))
  | @joining total a b pc slots ls rs f l l' r r' held cut path old before after left right il ir =>
    obtain ⟨lhs,rhs⟩ := split_support ready
    let src := parked a pc slots held ls f
    let dst := parked b pc slots held rs f
    have same : turn i l' r' = turn i l r := by simp only [turn,left.phase,right.phase]
    rcases turns (i := i) left right with take|take|⟨_,_,lp,rp⟩
    · exact nest (src := ⟨src,f,cut,.left,r⟩) (dst := ⟨dst,f,cut,.left,r'⟩) take (same.trans take)
        (il lhs) (fun next => .joining path old before after next right)
    · exact nest (src := ⟨src,f,cut,.right,l⟩) (dst := ⟨dst,f,cut,.right,l'⟩) take (same.trans take)
        (ir rhs) (fun next => .joining path old before after left next)
    · cases left <;> cases right <;> try contradiction
      apply single
      unfold One Banks.tick
      simp only [Option.bind,Scheduler.step]
      rw [Scheduler.visit.eq_def,Scheduler.visit.eq_def]
      dsimp only
      cases rejoin cut _ _ with
      | error => exact .error
      | ok =>
        apply Sync.next
        refine Tree.active path (joined old before after ?_ ?_ ?_ ?_) <;> assumption

end Vive.Compiler.Optimization.Scheduled.Replay
