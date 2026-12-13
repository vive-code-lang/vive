-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Execution
import Vive.Compiler.Correspondence.Tasks.History.Split
import Vive.Compiler.Correspondence.Tasks.History.Record
import Vive.Core.Reference.Interleaving.Launch

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference
open Scheduler (Task Activation World)
open Scheduling (Side)

private theorem Active.launch (act : Active p a w t v)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart yes no)) :
    ∃ policy, Interleaving.LaunchStep p policy a w no (t,v) := by
  cases act with
  | ran ran => exact ⟨_,Interleaving.launch_step (Interleaving.hit site) ran⟩
  | supplied host =>
    cases host with
    | ordinary ran => exact ⟨_,Interleaving.launch_step (Interleaving.hit site) ran⟩
    | waiting call _ _ _ _ => rw [site] at call; cases call
    | returned call _ _ _ _ => rw [site] at call; cases call

/-- Parse a completed history in chronological order. Each launch step
    records refusal at the same world or the two prepared workers. A
    pending join must consume both exact histories and one merge stamp
    before any further visit of its parent. -/
inductive Account (p : Checked) : List Side → Task → List Stamp → Returned → Prop where
  | finished (idle : Portion p path done.task log done.task) : Account p path done.task log done
  | visit (act : Active p a w t v)
      (launch : ∀ yes no, a.frame.proc.code[a.frame.pc]? = some (.step .joinStart yes no) →
        ∃ policy, Interleaving.LaunchStep p policy a w no (t,v))
      (rest : Account p path t tail finish) :
      Account p path (.active a) (⟨path,.active a,t,w,v⟩ :: tail) finish
  | both (weave : Weave xs ys initial) (first : Account p (path ++ [.left]) left xs l)
      (second : Account p (path ++ [.right]) right ys r)
      (ok : Scheduler.rejoin cut l.held r.held = .ok held)
      (rest : Account p path (.active (Returned.resume a site l r held bs)) tail finish) :
      Account p path (.joining a site cut left right) (initial ++ marker path a site cut l r held bs w :: tail) finish

theorem Portion.account {done : Returned} (h : Portion p path t log done.task) :
    Account p path t log done := by
  cases t with
  | returned =>
    have same := h.finished
    rw [← same] at h ⊢
    exact .finished h
  | active =>
    cases h with | cons step rest =>
    cases step with | direct event =>
    cases event with | frame act =>
    exact .visit act (fun _ _ => act.launch) rest.account
  | joining =>
    cases h.collect with
    | both l r weave first second ok rest =>
      exact .both weave first.account second.account ok rest.account
termination_by log.length
decreasing_by
  all_goals subst_vars
  all_goals try have h₁ := weave.first.length_le
  all_goals try have h₂ := weave.second.length_le
  all_goals simp only [List.length_append,List.length_cons]
  all_goals omega

variable {done : Returned}

theorem Account.scheduled
    (ran : Interleaving.Schedule.run p cfg policy t w ticks = .ok (done.task,v)) :
    ∃ log, Recorded (Scheduling.stock p cfg policy) id t w ticks log done.task v ∧
      Account p [] t log done := by
  obtain ⟨log,history⟩ := stock_log ran
  exact ⟨log,history,history.stock.account⟩

theorem Account.hosted
    (ran : Interleaving.Hosted.run driver p cfg policy t w ticks admission = .ok (done.task,v)) :
    ∃ log, Recorded (Scheduling.driven driver p cfg policy admission) Prod.fst t w ticks log done.task v ∧
      Account p [] t log done := by
  obtain ⟨log,history⟩ := hosted_log ran
  exact ⟨log,history,history.hosted.account⟩

/-- Include the chronological account of the built-in runner from its
    actual boot state. Its final memory and protocols match the receipt. -/
theorem Account.executed
    (ran : Scheduler.execute p q slots grants cfg policy fuel mem = .ok receipt)
    (ordinary : receipt.stop = .returned tag outputs) :
    let initial := Scheduler.boot q slots grants mem 17
    ∃ count ≤ fuel, ∃ log banks world, let done := Returned.mk tag outputs receipt.held banks
      Recorded (Scheduling.stock p cfg policy) id initial.1 initial.2 (List.range count) log done.task world ∧
        world.memory = receipt.memory ∧ world.protocols = receipt.protocols ∧ Account p [] initial.1 log done := by
  obtain ⟨n,bound,bs,world,run,memory,protocols⟩ := Interleaving.Schedule.executed_prefix ran
  rw [ordinary] at run
  obtain ⟨log,h,claim⟩ := Account.scheduled (done := ⟨tag,outputs,receipt.held,bs⟩) run
  exact ⟨n,bound,log,bs,world,h,memory,protocols,claim⟩

end Vive.Compiler.Correspondence.Tasks.History
