-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Tree

/-! The scheduler chooses the same child on paired trees. Repeating
a tick preserves that choice through every intermediate call frame. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Banks (Context state Rows atFrame parked keys)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {names : Names}
variable {a b : Context} {pc width i n : Nat} {s t : Slots} {held : Standard.Local} {ls rs : Rows} {w : World}

open Correspondence.Scheduling (Branch phase turn choose)
open Reference.Interleaving.Hosted (Forest)

theorem split_support (ready : Support p policy names (some (.joining parent f cut x y,w))) :
    Support p policy names (some (x,w)) ∧ Support p policy names (some (y,w)) := by
  constructor <;> rintro enable _ _ eq <;> cases eq <;>
    obtain ⟨_,_,_,safe,tree⟩ := ready enable rfl <;> cases tree
  all_goals exact ⟨_,_,_,safe,by assumption⟩

theorem nest {src dst : Branch} (pick : src.selected i x) (pick' : dst.selected i y)
    (action : MatchStep p q cfg policy names k (i/2) x y w)
    (next : ∀ {x' y'}, Tree p policy names k x' y' → Tree p policy names width (src.place x') (dst.place y')) :
    MatchStep p q cfg policy names width i (src.place x) (dst.place y) w := by
  intro z v ran
  rw [Scheduler.step,Branch.visit pick'] at ran
  change (Scheduler.step q cfg policy (i/2) w y).map dst.nest = _ at ran
  cases h : Scheduler.step q cfg policy (i/2) w y with
  | error _ => simp [h,Except.map] at ran
  | ok pair =>
    obtain ⟨child,after⟩ := pair
    rw [h] at ran
    cases ran
    obtain ⟨n,_,lo,hi,run,same⟩ := action _ _ h
    exact ⟨n,_,lo,hi,run.nest pick,next same⟩

theorem turns (left : Tree p policy names k x y) (right : Tree p policy names r a' b') :
    turn i x a' = .child .left ∨ turn i x a' = .child .right ∨
    (∃ l r, phase x = .done l ∧ phase a' = .done r) := by
  cases left <;> cases right <;> simp [turn,phase,choose] <;> omega

end Vive.Compiler.Optimization.Scheduled.Replay
