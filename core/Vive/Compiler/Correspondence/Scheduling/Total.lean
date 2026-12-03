-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Infinite

/-! Total correctness quantifies over all choices of scheduler tick.
    A terminal return, refusal or synchronous fault must meet the
    postcondition. A live state must take a successful step at every
    tick, with a well-founded tree of continuations. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Task)

abbrev Postcondition (σ : Type) := Option (Bool × Slots) → Standard.Local → Array System.Row → σ → Prop

/-- The postcondition is checked at the root's exit. Continuing an
    already returned task leaves it idle. -/
inductive Total (f : Runner σ) (post : Postcondition σ) : Task → σ → Prop where
  | done (valid : post (Link.outcome stop) held banks s) : Total f post (.returned stop held banks) s
  | live (running : phase t = .live)
      (enabled : ∀ tick, (Scheduler.visit (f tick) tick s t).isOk)
      (next : ∀ tick u v, Scheduler.visit (f tick) tick s t = .ok (u,v) → Total f post u v) : Total f post t s

/-- Any interpreter error fails the contract, including a failed
    provider dispatch. Repeated waits remain successful visits. -/
def Accepts (post : Postcondition σ) : Result (Snapshot × σ) → Prop
  | .error _ => False
  | .ok (.returned out held banks,s) => post out held banks s
  | .ok _ => True

def Safe (f : Runner σ) (post : Postcondition σ) (t : Task) (s : σ) :=
  ∀ ticks, Accepts post (recording f t s ticks).2

private theorem returned : phase (.returned stop held banks) ≠ .live := by cases stop <;> simp [phase]

variable {σ : Type} {f g : Runner σ}

private theorem continued (step : Scheduler.visit (f tick) tick s t = .ok (u,v)) :
    (recording f t s (tick :: ticks)).2 = (recording f u v ticks).2 := by
  simp only [recording,History.observe,trace_result,step,bind,Except.bind]

theorem Total.step (h : Total f post t s) (tick : Nat) :
    ∃ u v, Scheduler.visit (f tick) tick s t = .ok (u,v) ∧ Total f post u v := by
  cases h with
  | done ok => exact ⟨_,_,rfl,.done ok⟩
  | live _ enabled next =>
    have success := enabled tick
    cases ran : Scheduler.visit (f tick) tick s t with
    | error _ => rw [ran] at success; contradiction
    | ok pair => exact ⟨_,_,rfl,next _ _ _ ran⟩

theorem Total.safe (h : Total f post t s) : Safe f post t s := by
  intro ticks
  induction ticks generalizing t s with
  | nil =>
    cases h with
    | done valid => exact valid
    | live active _ _ =>
      cases t
      · trivial
      · exact (returned active).elim
      · trivial
  | cons tick rest ih =>
    obtain ⟨u,v,ran,next⟩ := h.step tick
    rw [continued ran]
    exact ih next

theorem Total.finite (h : Total f post t s) : ¬ Diverges f (t,s) := by
  induction h with
  | done _ =>
    intro d
    obtain ⟨_,⟨live,_⟩,_⟩ := d.tail
    exact returned live
  | live _ _ _ ih =>
    intro d
    obtain ⟨⟨_,_⟩,⟨_,tick,ran⟩,tail⟩ := d.tail
    exact ih tick _ _ ran tail

private theorem Safe.enabled (h : Safe f post t s) (tick : Nat) : (Scheduler.visit (f tick) tick s t).isOk := by
  have ran := h [tick]
  cases step : Scheduler.visit (f tick) tick s t with
  | ok => rfl
  | error _ => simp [recording,History.observe,trace_result,step,bind,Except.bind,Except.map,Accepts] at ran

private theorem Safe.tail (h : Safe f post t s) (step : Scheduler.visit (f tick) tick s t = .ok (u,v)) :
    Safe f post u v := fun ticks => continued step ▸ h (tick :: ticks)

private def Open (f : Runner σ) (post : Postcondition σ) (v : Task × σ) :=
  Safe f post v.1 v.2 ∧ ¬ Total f post v.1 v.2

private theorem Open.more (h : Open f post state) : ∃ next, Continues f state next ∧ Open f post next := by
  obtain ⟨t,s⟩ := state
  obtain ⟨safe,invalid⟩ := h
  have live : phase t = .live := by
    cases t with
    | returned _ _ _ => exact (invalid (.done (safe []))).elim
    | active | joining => rfl
  apply Classical.byContradiction
  intro terminal
  apply invalid
  refine .live live safe.enabled ?_
  intro tick u v step
  apply Classical.byContradiction
  intro failed
  exact terminal ⟨(u,v),⟨live,tick,step⟩,safe.tail step,failed⟩

/-- Every bad computation has a finite counterexample or an infinite
    schedule that keeps the root live. -/
theorem total_iff : Total f post t s ↔ Safe f post t s ∧ ¬ Diverges f (t,s) := by
  constructor
  · exact fun h => ⟨h.safe,h.finite⟩
  · rintro ⟨safe,finite⟩
    apply Classical.byContradiction
    intro fails
    have start : Open f post (t,s) := ⟨safe,fails⟩
    exact finite (Analysis.Infinite.coinduct start (fun _ h => h.more))

theorem safe_iff (histories : Equivalent (recording f t s) (recording g u v)) :
    Safe f post t s ↔ Safe g post u v := by
  constructor
  · intro proof ticks
    obtain ⟨other,_,eq⟩ := histories.backward ticks
    rw [eq]
    exact proof other
  · intro proof ticks
    obtain ⟨other,_,eq⟩ := histories.forward ticks
    rw [eq]
    exact proof other

theorem total_equivalent (histories : Equivalent (recording f t s) (recording g u v))
    (infinite : Diverges f (t,s) ↔ Diverges g (u,v)) :
    Total f post t s ↔ Total g post u v := by
  rw [total_iff,total_iff,safe_iff histories,infinite]

/-- The first n selections of a (possibly stateful, precomputed)
    infinite scheduling policy. -/
def firstTicks (choose : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => choose 0 :: firstTicks (fun k => choose (k+1)) n

/-- Under the total-correctness judgment every particular infinite
    schedule has a finite prefix reaching a permitted terminal state. -/
theorem Total.returns (h : Total f post t s) (choose : Nat → Nat) :
    ∃ n stop held banks state, (trace f id t s (firstTicks choose n)).result = .ok (.returned stop held banks,state) ∧
      post (Link.outcome stop) held banks state := by
  induction h generalizing choose with
  | done valid => exact ⟨0,_,_,_,_,rfl,valid⟩
  | @live t s _ available _ ih =>
    have enabled := available (choose 0)
    cases step : Scheduler.visit (f (choose 0)) (choose 0) s t with
    | error _ => rw [step] at enabled; contradiction
    | ok next =>
      obtain ⟨u,v⟩ := next
      obtain ⟨n,stop,held,banks,host,ran,ok⟩ := ih _ _ _ step (fun k => choose (k+1))
      exact ⟨n+1,stop,held,banks,host,by rw [firstTicks,trace_result,step]; exact ran,ok⟩

end Vive.Compiler.Correspondence.Scheduling
