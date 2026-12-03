-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Tree
import Vive.Compiler.Optimization.Banks.Rejoin

/-! An arm returns all the positions delegated by its parent. Rejoining
restores exactly those positions and the corresponding banks. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Banks (Context state Rows atFrame parked keys)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {names : Names}
variable {a b : Context} {pc width i y n : Nat} {s t : Slots} {held : Standard.Local} {ls rs : Rows} {w : World}

open Visibility (PrefixEqual)

private theorem restored (eq : PrefixEqual xs.length u v) : restoreArgs s xs u = restoreArgs s xs v :=
  unmasked ((show Agree [] s s from rfl).restore (fun _ _ => rfl) eq)

theorem joined (old : Live p policy a.proc b.proc pc s s ls rs)
    (left : Parallel.site a.proc pc = .ok f) (right : Parallel.site b.proc pc = .ok f)
    (us : PrefixEqual f.left.slots.length x x') (vs : PrefixEqual f.right.slots.length z z')
    (ms : keys u = keys u') (ns : keys v = keys v') :
    Live p policy a.proc b.proc (f.continuation l r) (Banks.joinedSlots s f x z) (Banks.joinedSlots s f x' z')
      (Banks.joinedRows ls f u v) (Banks.joinedRows rs f u' v') := by
  have agrees : Banks.joinedSlots s f x z = Banks.joinedSlots s f x' z' := by
    unfold Banks.joinedSlots
    rw [restored us,restored vs]
  refine ⟨?_,?_,by rw [agrees]; rfl,by simp [Banks.joinedRows,Banks.reassign_size,old.width],Banks.reassign_keys (Banks.reassign_keys old.banks ms) ns⟩
  · refine Interleaving.replayJoin (trace := Prior p policy a.proc) left ?_ ?_ ?_
    · intro _ _ gate
      exact old.past.scheduled gate .gate
    all_goals intro _ _ _ _ _ call prior _; exact prior.resumed call
  · obtain ⟨_,gate,⟨_,first⟩,⟨_,yes,no⟩⟩ := ParallelReturn.site_calls _ _ _ right
    have here := (old.here.next gate (.head _)).taken first rfl l
    cases l
    · exact here.taken no rfl r
    · exact here.taken yes rfl r

end Vive.Compiler.Optimization.Scheduled.Replay
