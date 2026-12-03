-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Decisions.Search
import Vive.Core.Reference.Library.Execution
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! Infer the observable serial outcome as a decision tree over run
    policies. At each leaf, check the same observation under all
    schedules and every policy that reaches the leaf. -/
namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference

open Scheduler (Task World)
open Interleaving.Runnable (grants)
open Vive.Runtime.Service (RunOptions)

abbrev Decode (α : Type) := Machine.Stop → Memory → Result α

def Ran (obs : Decode α) (raw : Result (Machine.Stop × Memory)) (x : α) :=
  ∃ s m, raw = .ok (s,m) ∧ obs s m = .ok x

private def Serial (graph : Checked) (obs : Decode α) (post : RunPolicy → α → Prop)
    (n : Nat) (f : Machine.Frame) (stack : List Machine.Continuation) (m : Memory) (p : RunPolicy) (x : α) :=
  Ran obs (Machine.exec graph p n f stack m) x ∧ post p x

private def serial (graph : Checked) (obs : Decode α) {post : RunPolicy → α → Prop}
    (done : ∀ h x, Result (PLift (Valid h (post · x))))
    (n : Nat) (f : Machine.Frame) (stack : List Machine.Continuation) (m : Memory) (h : History) :
    Result (Tree h (Serial graph obs post n f stack m)) :=
  match n with
  | 0 => .error "serial path exceeds the supplied depth"
  | n+1 =>
    split h (question f m) fun sample hs eq =>
      match ran : Machine.advance graph sample f stack m with
      | .error why => .error why
      | .ok (.stop s z) =>
        match dec : obs s z with
        | .error why => .error why
        | .ok v => do
          let accepted ← done hs v
          return ⟨.value v,by
            intro p valid
            have one := (advance (eq p valid)).trans ran
            exact ⟨⟨s,z,by rw [Machine.exec,one]; rfl,dec⟩,accepted.down p valid⟩⟩
      | .ok (.next next rest z) => do
        let more ← serial graph obs done n next rest z hs
        return ⟨more.val,by
          intro p valid
          have one := (advance (eq p valid)).trans ran
          unfold Serial
          rw [Machine.exec,one]
          exact more.property p valid⟩

def same (obs : Decode α) (x : α) : Post := fun _ s m => obs s m = .ok x

private def matchValue [DecidableEq α] (obs : Decode α) (x : α) : Witness (same obs x) :=
  fun _ s m => match dec : obs s m with
    | .error why => .error why
    | .ok y => if h : y = x then .ok ⟨fun _ _ => dec.trans (congrArg Except.ok h)⟩
      else .error "a worker schedule changed the terminal observation"

def origin (q : CheckedProc) (args : Slots) (m : Memory) := Scheduler.boot q args (grants q) m 17

def Scheduled (graph : Checked) (cfg : RunOptions) (q : CheckedProc) (args : Slots) (m : Memory)
    (n : Nat) (obs : Decode α) (p : RunPolicy) (x : α) :=
  Reaches graph cfg n (same obs x) (origin q args m).1 (origin q args m).2 p

structure Budget where
  serial : Nat
  workers : Nat

def Budget.public (g : Checked) (b : Budget) : Nat :=
  if g.procs.any Capabilities.usesSchedule then b.workers else b.serial

def Agreement (graph : Checked) (cfg : RunOptions) (q : CheckedProc) (args : Slots) (m : Memory)
    (b : Budget) (obs : Decode α) (p : RunPolicy) (x : α) :=
  (∀ fuel, b.serial ≤ fuel → Ran obs (Machine.exec graph p fuel (Machine.frame q args) [] m) x) ∧
    Scheduled graph cfg q args m b.workers obs p x

abbrev Certificate (graph : Checked) (cfg : RunOptions) (q : CheckedProc) (args : Slots) (m : Memory)
    (b : Budget) (obs : Decode α) :=
  {d : Diagram α // ∀ p, Agreement graph cfg q args m b obs p (d.read p)}

def certify [DecidableEq α] (graph : Checked) (cfg : RunOptions) (q : CheckedProc) (args : Slots) (m : Memory)
    (b : Budget) (obs : Decode α) : Result (Certificate graph cfg q args m b obs) := do
  let state := origin q args m
  let d ← serial graph obs (post := Scheduled graph cfg q args m b.workers obs)
    (fun h x => search graph cfg (matchValue obs x) b.workers state.1 state.2 h) b.serial (Machine.frame q args) [] m []
  return ⟨d.val,by
    intro policy
    obtain ⟨⟨s,z,ran,out⟩,scheduled⟩ := d.property policy (start policy)
    exact ⟨fun fuel le => ⟨s,z,Library.more ran le,out⟩,scheduled⟩⟩

theorem Agreement.callable (cert : Agreement graph {} q args m b obs p x) (caps : Capabilities.checkCallableRoot graph q.decl.name = .ok ())
    (len : b.public graph ≤ fuel) : Ran obs (Scheduler.callable graph q args p fuel m) x := by
  unfold Scheduler.callable
  by_cases sched : graph.procs.any Capabilities.usesSchedule <;> simp only [Budget.public,sched,Bool.false_eq_true,if_false,if_true] at len
  · obtain ⟨s,h,b,z,ran,ok⟩ := cert.2.finish (ticks := List.range fuel) (by simpa using len)
    have out : Scheduler.execute graph q args (grants q) {} p fuel m = .ok (Scheduler.report s h b z) :=
      Interleaving.Schedule.executed_iff.mpr ⟨_,_,_,_,ran,rfl⟩
    unfold grants at out
    simp only [sched,Bool.not_true,Bool.false_eq_true,if_false,caps,Scheduler.Engine.run,out,bind,Except.bind,pure,Except.pure]
    exact ⟨s,z.memory,rfl,ok⟩
  · simpa [sched] using cert.1 fuel len

theorem Agreement.observed (cert : Agreement graph {} q args m b obs p x)
    (ran : Scheduler.callable graph q args p fuel m = .ok (s,z)) : obs s z = .ok x := by
  unfold Scheduler.callable at ran
  by_cases sched : graph.procs.any Capabilities.usesSchedule
  · simp only [sched,Bool.not_true,Bool.false_eq_true,if_false] at ran
    obtain ⟨_,_,rest⟩ := Result.bind_ok ran
    obtain ⟨_,_,rest⟩ := Result.bind_ok rest
    obtain ⟨_,run,done⟩ := Result.bind_ok rest
    cases done
    obtain ⟨_,_,_,_,took,rfl⟩ := Interleaving.Schedule.executed_iff.mp run
    exact cert.2.terminal took
  · have serial : Machine.exec graph p fuel (Machine.frame q args) [] m = .ok (s,z) := by simpa [sched] using ran
    obtain ⟨_,_,later,out⟩ := cert.1 (max fuel b.serial) (Nat.le_max_right _ _)
    cases (Library.more serial (Nat.le_max_left _ _)).symm.trans later
    exact out

end ViveProofs.Concurrency.Decisions
