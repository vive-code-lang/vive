-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Routing
import Vive.Compiler.Optimization.Banks.Clock

/-! Expand an optimized scheduler visit at the selected leaf by repeating
the same tick through call entry and return. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Correspondence.Scheduling (phase Branch)
variable {p : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {i : Nat}

/-- All intermediate tasks remain eligible for the same selector. -/
inductive Burst (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (i : Nat) :
    Nat → Task → World → Task → World → Prop where
  | one (run : Scheduler.step p cfg policy i w t = .ok (u,v)) : Burst p cfg policy i 1 t w u v
  | next (run : Scheduler.step p cfg policy i w t = .ok (u,v)) (same : phase t = phase u)
      (rest : Burst p cfg policy i n u v z m) : Burst p cfg policy i (n+1) t w z m

theorem Burst.run (path : Burst p cfg policy i n t w z m) :
    Interleaving.Schedule.run p cfg policy t w (List.replicate n i) = .ok (z,m) := by
  induction path with
  | one run => rw [List.replicate_succ,Interleaving.Schedule.run,run]; rfl
  | next run _ _ ih => rw [List.replicate_succ,Interleaving.Schedule.run,run]; exact ih

private theorem placed (b : Branch) : phase (b.place t) = .live := by unfold Branch.place; split <;> rfl

private theorem lift {b : Branch} (pick : b.selected i t) (run : Scheduler.step p cfg policy (i/2) w t = .ok (u,v)) :
    Scheduler.step p cfg policy i w (b.place t) = .ok (b.place u,v) := by
  rw [Scheduler.step,Branch.visit pick]
  change (Scheduler.step p cfg policy (i/2) w t).map b.nest = _
  rw [run]
  rfl

theorem Burst.nest {b : Branch} (step : Burst p cfg policy (i/2) n t w z m) (pick : b.selected i t) :
    Burst p cfg policy i n (b.place t) w (b.place z) m := by
  induction step with
  | one run => exact .one (lift pick run)
  | next run same _ ih =>
    apply Burst.next (lift pick run) (by rw [placed,placed])
    exact ih (by simpa only [Branch.selected,Correspondence.Scheduling.turn,same] using pick)

theorem done {v : Result α} (seen : v.toOption = some out) : v = .ok out := by
  cases v <;> cases seen; rfl

theorem tick (one : Banks.tick p cfg policy i (some (a,w)) = some (b,v)) :
    Scheduler.step p cfg policy i w a = .ok (b,v) := done one

end Vive.Compiler.Optimization.Scheduled.Replay
