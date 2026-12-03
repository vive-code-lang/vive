-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.History

namespace Vive.Core.Reference.Interleaving.Schedule
open Scheduler (Activation World Task Outcome)

private theorem extend (seen : run p cfg policy task w ticks = .ok (t,v))
    (next : Scheduler.step p cfg policy tick v t = .ok (last,n)) :
    run p cfg policy task w (ticks ++ [tick]) = .ok (last,n) := by
  induction ticks generalizing task w with
  | nil => cases seen; simp [run,next,bind,Except.bind]
  | cons t rest ih =>
    obtain ⟨⟨_,_⟩,step,go⟩ := Result.bind_ok seen
    simpa [run,step,bind,Except.bind] using ih go

private theorem loop {α : Type} {first last : α} {ticks : List Nat} {step : Nat → α → Result (ForInStep α)} (P : α → Prop)
    (work : (forIn ticks first step : Result α) = .ok last) (start : P first)
    (keep : ∀ i a b, P a → step i a = .ok b →
      match b with | .done v => P v | .yield v => P v) : P last := by
  induction ticks generalizing first with
  | nil => cases work; exact start
  | cons i rest ih =>
    rw [List.forIn_cons] at work
    obtain ⟨b,moved,next⟩ := Result.bind_ok work
    have after := keep i _ _ start moved
    cases b with
    | done => cases next; exact after
    | yield => exact ih next after

private abbrev State := MProd (Option Outcome) (MProd Task World)

private def Observed (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy)
    (start : Task) (initial : World) (s : State) : Prop :=
  (∃ ticks, run p cfg policy start initial ticks = .ok (s.snd.fst,s.snd.snd)) ∧
  (∀ out, s.fst = some out → ∃ banks, s.snd.fst = .returned out.stop out.held banks ∧
    s.snd.snd.memory = out.memory ∧ s.snd.snd.protocols = out.protocols)

/-- The executable runner observes a prefix of the same scheduler step.
    Its final bank receipt projection does not change the returned frame or memory. -/
theorem executed_state (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out) :
    let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory}
      (System.initial args.size).toArray root.decl.locals.length
    ∃ ticks last w, run p cfg policy (.active {frame := Machine.frame root args,held := grants.initial 17,banks})
      start ticks = .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory ∧ w.protocols = out.protocols := by
  unfold Scheduler.execute at done
  generalize Scheduler.privateBanks _ _ _ = init at done ⊢
  obtain ⟨banks,world⟩ := init
  dsimp only at done ⊢
  obtain ⟨⟨end?,task,final⟩,walk,receipt⟩ := Result.bind_ok done
  cases end? <;> cases receipt
  let start : Task := .active {frame := Machine.frame root args,held := grants.initial 17,banks}
  have seen : Observed p cfg policy start world ⟨some out,task,final⟩ := by
    rw [Std.Range.forIn_eq_forIn_range'] at walk
    apply loop _ walk ⟨⟨[],rfl⟩,by simp⟩
    intro tick ⟨_,current,w⟩ b ⟨⟨ticks,seen⟩,_⟩ ran
    dsimp only at ran
    split at ran
    · cases ran
      refine ⟨⟨_,seen⟩,?_⟩
      intro saved eq; cases eq; exact ⟨_,rfl,rfl,rfl⟩
    · simp only [pure,Except.pure,bind,Except.bind] at ran
      split at ran
      · cases ran; exact ⟨⟨_,seen⟩,by simp⟩
      · cases action : Scheduler.step p cfg policy tick w current with
        | error => simp [action] at ran
        | ok next =>
          obtain ⟨_,_⟩ := next
          rw [action] at ran
          cases ran
          exact ⟨⟨_,extend seen action⟩,by simp⟩
  obtain ⟨⟨ticks,ran⟩,observed⟩ := seen
  obtain ⟨last,task,mem⟩ := observed out rfl
  exact ⟨ticks,last,final,by rw [← task]; exact ran,mem⟩

theorem executed (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out) :
    let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory}
      (System.initial args.size).toArray root.decl.locals.length
    ∃ ticks last w, run p cfg policy (.active {frame := Machine.frame root args,held := grants.initial 17,banks})
      start ticks = .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory := by
  obtain ⟨ticks,last,w,ran,mem,_⟩ := executed_state done
  exact ⟨ticks,last,w,ran,mem⟩

/-- The built-in scheduler and arbitrary schedules have the same
    ownership guarantee whenever they reach an ordinary exit. -/
theorem execute (cert : FrameOccupancy.Composition.Certificate source p name)
    (resolved : p.findProc? name = some root) (proof : Protected p)
    (inputs : FrameOccupancy.Composition.Inputs p.records root.decl args)
    (done : Scheduler.execute p root args grants cfg policy fuel memory = .ok out)
    (exit : out.stop = .returned ok slots) :
    FrameOccupancy.Composition.Returned root.decl args ok slots ∧
      ∀ i : Fin root.decl.args.length, descriptor root i.val = true → slots[i.val]? = args[i.val]? := by
  obtain ⟨_,_,_,ran,_⟩ := executed done
  rw [exit] at ran
  exact returned cert resolved proof inputs ran

end Vive.Core.Reference.Interleaving.Schedule
