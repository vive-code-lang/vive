-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Trace
import Vive.Compiler.Correspondence.Scheduling.Host
import Vive.Compiler.Correspondence.Scheduling.Reverse
import Vive.Core.Reference.Interleaving.History

/-! The recorded result is exactly the result of the actual scheduler
    fold. The extra events identify the selected worker and the state
    it exposed after each action. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference Interleaving
open Scheduler (World Task Activation)

def stock (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) : Runner World :=
  fun _ => Scheduler.active p cfg policy

def driven (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admission : Nat → Activation → Bool) : Runner (World × σ) :=
  fun tick => Hosted.select driver p cfg policy (admission tick)

theorem stock_result :
    (trace (stock p cfg policy) see t w ticks).result = Schedule.run p cfg policy t w ticks := by
  induction ticks generalizing t w with
  | nil => rfl
  | cons tick rest ih => simp only [trace_result,stock,ih,Schedule.run]

theorem driven_result :
    (trace (driven driver p cfg policy f) see t w ticks).result = Hosted.run driver p cfg policy t w ticks f := by
  induction ticks generalizing t w with
  | nil => rfl
  | cons tick rest ih => simp only [trace_result,driven,ih,Hosted.run]

variable {p q : Checked} {root : String} {mode : Pace}

theorem stock_handlers (c : Certificate p q root mode) (tick : Nat) :
    Handlers p c.scope Eq (stock p cfg policy tick) (stock q cfg policy tick) := by
  refine ⟨?_,fun _ _ _ h => jump h,fun _ _ _ h => jump h⟩
  rintro _ _ _ _ rfl s rule
  exact activeReady c s rule

theorem driven_handlers {c : Certificate p q root mode}
    (replies : Replies c first second rel) (admit : ∀ tick, Policies c (f tick) (g tick)) (tick : Nat) :
    Handlers p c.scope (States rel) (driven first p cfg policy f tick) (driven second q cfg policy g tick) := by
  refine ⟨?_,fun _ _ _ h => selectedJump h,fun _ _ _ h => selectedJump h⟩
  rintro _ _ ⟨w,u⟩ ⟨v,t⟩ ⟨eq,hosts⟩ s rule
  change w = v at eq
  subst v
  exact selectReady s rule hosts replies (admit tick)

def recording (runner : Runner σ) (t : Task) (s : σ) (ticks : List Nat) :=
  (trace runner id t s ticks).observe id

theorem recording_stock :
    (recording (stock p cfg policy) t w ticks).2 =
      (Schedule.run p cfg policy t w ticks).map (project id) := by
  simp only [recording,History.observe,stock_result]

theorem recording_driven :
    (recording (driven driver p cfg policy f) t s ticks).2 =
      (Hosted.run driver p cfg policy t s ticks f).map (project id) := by
  simp only [recording,History.observe,driven_result]

/-- Each finite schedule can be replayed, preserving the tick labels
    on visible actions. Only the number of successive uses of a tick
    can change. -/
def Replays (l r : List Nat → α) := ∀ ticks, ∃ other, Retimed ticks other ∧ l ticks = r other

structure Equivalent (l r : List Nat → α) : Prop where
  forward : Replays l r
  backward : Replays r l

theorem Equivalent.range (h : Equivalent l r) : (∃ ticks, l ticks = out) ↔ (∃ ticks, r ticks = out) := by
  constructor
  · rintro ⟨ticks,eq⟩
    obtain ⟨other,_,same⟩ := h.forward ticks
    exact ⟨other,same.symm.trans eq⟩
  · rintro ⟨ticks,eq⟩
    obtain ⟨other,_,same⟩ := h.backward ticks
    exact ⟨other,same.symm.trans eq⟩

theorem Equivalent.clock (same : ∀ ticks, l ticks = r ticks) : Equivalent l r :=
  ⟨fun ticks => ⟨ticks,.id ticks,same ticks⟩,fun ticks => ⟨ticks,.id ticks,(same ticks).symm⟩⟩

theorem Tasks.replay {σ : Type} {s v : σ} {rel : σ → σ → Prop} {f g : Runner σ}
    (pair : Tasks p scope t u) (states : rel s v)
    (same : ∀ x y, rel x y → x = y)
    (steps : ∀ tick, Handlers p scope rel (f tick) (g tick)) :
    Replays (recording f t s) (recording g u v) := by
  intro ticks
  obtain ⟨other,h,ran⟩ := pair.history (see := id) (view := id) states same steps ticks
  exact ⟨other,h,ran.observe same⟩

private theorem Results.symm {σ : Type} {x y : Result (Option Effect × σ)}
    (h : Results (Answers Eq) x y) : Results (Answers Eq) y x := by
  cases x <;> cases y <;> first | contradiction | exact Eq.symm h | exact ⟨h.1.symm,h.2.symm⟩

theorem Replies.reverse {c : Certificate p q root mode} (replies : Replies c first second Eq) :
    Replies c.reverse second first Eq := by
  intro n inside b a r l native args m s t eq
  obtain ⟨_,_,left,right,body⟩ := c.lookup n inside
  cases Option.some.inj (left.symm.trans l)
  cases Option.some.inj (right.symm.trans r)
  rw [←body.header.2.2.1] at native
  exact (replies inside l r native args m t s eq.symm).symm

end Vive.Compiler.Correspondence.Scheduling
