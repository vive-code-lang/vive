-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Advance

/-! Every finite prepared schedule has a linked schedule with the
same observation and at most three times the number of selectors. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Interleaving.Schedule (run)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}

private theorem during (ready : Support p policy names (some (x,w)))
    (ran : Scheduler.step p cfg policy i w x = .ok (next,z)) : Support p policy names (some (next,z)) := by
  have model := ready.tick (i := i) (cfg := cfg)
  simpa only [Banks.tick,Option.bind,ran,Except.toOption] using model

theorem Burst.ready (burst : Burst p cfg policy i n x w u z) (h : Support p policy names (some (x,w))) :
    Support p policy names (some (u,z)) := by
  induction burst with
  | one step => exact during h step
  | next step _ _ ih => exact ih (during h step)

/-- Expand each supplied selector independently. Every intermediate
task reached by a burst is eligible for its parent’s choice. -/
theorem Tree.follows (pair : Tree p policy names width x y) (links : Linked p q names)
    (ready : Support p policy names (some (x,w))) (tgt : run q cfg policy y w selectors = .ok (after,z)) :
    ∃ trace final_, selectors.length ≤ trace.length ∧ trace.length ≤ 3*selectors.length ∧
      run p cfg policy x w trace = .ok (final_,z) ∧ Tree p policy names width final_ after := by
  induction selectors generalizing x y w with
  | nil => cases tgt; exact ⟨[],_,by simp,by simp,rfl,pair⟩
  | cons i rest ih =>
    obtain ⟨⟨next,w'⟩,step,then_⟩ := Result.bind_ok tgt
    obtain ⟨k,y',lo,hi,segment,both⟩ := pair.advance links ready _ _ step
    obtain ⟨trace,final_,low,high,more,end_⟩ := ih both (segment.ready ready) then_
    refine ⟨List.replicate k i ++ trace,final_,by simp only [List.length_cons,List.length_append,List.length_replicate]; omega,
      by simp only [List.length_cons,List.length_append,List.length_replicate]; omega,?_,end_⟩
    rw [Interleaving.Schedule.run_append,segment.run]
    exact more

theorem Tree.returned (paired : Tree p policy names width final_ (.returned stop held rs)) :
    ∃ before ls, final_ = .returned before held ls ∧ observed width before = observed width stop ∧ Banks.keys ls = Banks.keys rs := by
  cases paired with
  | done slots keys =>
    refine ⟨_,_,rfl,?_,keys⟩
    simp only [observed,Option.some.injEq,Prod.mk.injEq,true_and]
    exact List.map_congr_left (fun i hi => slots i (List.mem_range.mp hi))

end Vive.Compiler.Optimization.Scheduled.Replay
