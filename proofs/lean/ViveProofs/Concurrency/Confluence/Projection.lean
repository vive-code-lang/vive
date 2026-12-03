-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Order
import ViveProofs.Concurrency.Routing
import Vive.Core.Reference.Interleaving.Execute

/-! Record the frame and its ordinary call stack immediately before
    each selected leaf executes. Joins and terminal padding have no
    selected frame. Count those turns in the elapsed ticks. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference Interleaving
open Scheduler (Task World Activation)
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Scheduling (turn phase choose forms)

def thread (a : Activation) : Thread := ⟨a.frame,a.stack⟩

def job : Task → Job
  | .active a => .live (thread a)
  | .returned s .. => .done s
  | .joining a site _ l r => .join (thread a) site (job l) (job r)

theorem job.done (h : job t = .done result_) : ∃ hs bs, t = .returned result_ hs bs := by
  cases t <;> cases h
  exact ⟨_,_,rfl⟩

def picked (tick : Nat) : Task → List Thread
  | .active a => [thread a]
  | .returned .. => []
  | .joining _ _ _ l r =>
    match turn tick l r with
    | .child .left => picked (tick/2) l
    | .child .right => picked (tick/2) r
    | _ => []

structure Recording where
  frames : List Thread
  elapsed : Nat
  result : Result (Task × World)

def observe (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) : List Nat → Recording
  | [] => ⟨[],0,.ok (t,w)⟩
  | i::ticks =>
    if phase t = .live then
      match Scheduler.step p cfg policy i w t with
      | .error e => ⟨[],0,.error e⟩
      | .ok (u,z) =>
        let more := observe p cfg policy u z ticks
        ⟨picked i t ++ more.frames,more.elapsed+1,more.result⟩
    else ⟨[],0,.ok (t,w)⟩

abbrev frames (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) (ticks : List Nat) :=
  (observe p cfg policy t w ticks).frames

abbrev elapsed (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) (ticks : List Nat) :=
  (observe p cfg policy t w ticks).elapsed

theorem recorded : (observe p cfg policy t w ticks).result = Schedule.run p cfg policy t w ticks := by
  induction ticks generalizing t w with
  | nil => rfl
  | cons i rest ih =>
    by_cases work : phase t = .live
    · simp only [observe,if_pos work,Schedule.run]
      cases Scheduler.step p cfg policy i w t with
      | error _ => rfl
      | ok pair => exact ih
    · rw [observe,if_neg work]
      cases t <;> first | contradiction | simp

@[simp] theorem observed_idle : observe p cfg policy (.returned result_ hs bs) w ticks =
    ⟨[],0,.ok (.returned result_ hs bs,w)⟩ := by
  induction ticks with
  | nil => rfl
  | cons _ _ _ => cases result_ <;> rfl

/-- Evidence for one transition with the projected before/after task.
    P restricts the instructions exercised by the witnessing schedule. -/
inductive Local (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (P : Thread → Prop) : Relation
  | take (ran : Scheduler.active p cfg policy a w = .ok (t,v)) (allowed : P (thread a)) :
      Local p cfg policy P (thread a) (job t)

inductive Effects (p : Checked) (cfg : RunOptions) (policy : RunPolicy) : World → List Thread → World → Prop
  | nil : Effects p cfg policy w [] w
  | next (ran : Scheduler.active p cfg policy a w = .ok (child,v)) (tail : Effects p cfg policy v xs z) :
      Effects p cfg policy w (thread a :: xs) z

theorem Effects.append (a : Effects p cfg policy w xs v) (b : Effects p cfg policy v ys z) :
    Effects p cfg policy w (xs++ys) z := by
  induction a with
  | nil => exact b
  | next ran _ ih => exact .next ran (ih b)

private theorem settle {l r : Task} (wait : ∀ side, turn tick l r ≠ .child side)
    (ran : Scheduler.step p cfg policy tick w (.joining a site cut l r) = .ok (u,z)) :
    Step R (job (.joining a site cut l r)) (job u) [] ∧ w = z := by
  induction l using forms <;> induction r using forms
  all_goals first
    | exact (wait _ rfl).elim
    | cases ran; exact ⟨.faultLeft,rfl⟩
    | cases ran; exact ⟨.faultRight,rfl⟩
    | obtain ⟨_,_,out⟩ := Result.bind_ok ran; cases out; exact ⟨.collect,rfl⟩

private theorem childLeft (selected : turn tick l r = .child .left) : phase l = .live := by
  cases x : phase l <;> cases y : phase r <;> simp_all [turn,Vive.Compiler.Correspondence.Scheduling.choose]

private theorem childRight (selected : turn tick l r = .child .right) : phase r = .live := by
  cases x : phase l <;> cases y : phase r <;> simp_all [turn,Vive.Compiler.Correspondence.Scheduling.choose]

private theorem visit {P : Thread → Prop} (live : phase t = .live) (allowed : ∀ f ∈ picked tick t, P f)
    (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    Step (Local p cfg policy P) (job t) (job u) (picked tick t) ∧ Effects p cfg policy w (picked tick t) z := by
  induction t generalizing tick u with
  | active a => exact ⟨.live (.take ran (allowed _ List.mem_cons_self)),.next ran .nil⟩
  | returned stop _ _ => cases stop <;> contradiction
  | joining a site c l r il ir =>
    cases h : turn tick l r with
    | child side =>
      simp only [picked,h] at allowed ⊢
      cases side
      · obtain ⟨child,rfl,step⟩ := Routing.moved ⟨a,site,c,.left,r⟩ h ran
        obtain ⟨selected,eff⟩ := il (childLeft h) allowed step
        exact ⟨.left selected,eff⟩
      · obtain ⟨child,rfl,step⟩ := Routing.moved ⟨a,site,c,.right,l⟩ h ran
        obtain ⟨selected,eff⟩ := ir (childRight h) allowed step
        exact ⟨.right selected,eff⟩
    | collect | propagate =>
      obtain ⟨step,rfl⟩ := settle (R := Local p cfg policy P) (fun _ => by rw [h]; simp) ran
      simp only [picked,h]
      exact ⟨step,.nil⟩

theorem project {P : Thread → Prop} (allowed : ∀ f ∈ frames p cfg policy t w ticks, P f)
    (ran : Schedule.run p cfg policy t w ticks = .ok (u,z)) :
    let history := frames p cfg policy t w ticks
    Run (Local p cfg policy P) (job t) ticks.length (elapsed p cfg policy t w ticks) (job u) history ∧ Effects p cfg policy w history z := by
  induction ticks generalizing t w with
  | nil => cases ran; exact ⟨.stop,.nil⟩
  | cons tick rest ih =>
    have runLive (live : phase t = .live) :
        Run (Local p cfg policy P) (job t) (tick::rest).length (elapsed p cfg policy t w (tick::rest)) (job u) (frames p cfg policy t w (tick::rest)) ∧
          Effects p cfg policy w (frames p cfg policy t w (tick::rest)) z := by
      obtain ⟨⟨next,v⟩,move,tail⟩ := Result.bind_ok ran
      simp only [frames,elapsed,observe,move,if_pos live] at allowed ⊢
      obtain ⟨s,before⟩ := visit live (fun f h => allowed f (List.mem_append_left _ h)) move
      obtain ⟨remaining,after⟩ := ih (fun f h => allowed f (List.mem_append_right _ h)) tail
      exact ⟨.next s remaining,before.append after⟩
    cases t with
    | active | joining => exact runLive rfl
    | returned =>
      rw [Schedule.idle] at ran
      cases ran
      simp only [frames,elapsed,observed_idle]
      exact ⟨.idle,.nil⟩

end ViveProofs.Concurrency.Confluence
