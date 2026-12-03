-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Routing

/-! Match one scheduler visit with a finite segment at the same leaf.
    The segment can omit a jump, take a single common step, or execute
    leading silent jumps before the common step. In a nested task tree
    every leading jump keeps the chosen child eligible at the same tick. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task)

abbrev Stepper (σ : Type) := Activation → σ → Result (Task × σ)

inductive Segment (move : Stepper σ) (tick : Nat) :
    Task → σ → Option Action → Result (Task × σ) → Prop where
  | stay : Segment move tick t s none (.ok (t,s))
  | one : Segment move tick t s (action tick t) (Scheduler.visit move tick s t)
  | delay (silent : action tick t = none) (step : Scheduler.visit move tick s t = .ok (u,s))
      (same : snapshot t = snapshot u) (more : Segment move tick u s label result) :
      Segment move tick t s label result

theorem Segment.nest {b : Branch} (span : Segment move (tick/2) t s label result)
    (pick : b.selected tick t) :
    Segment move tick (b.place t) s (label.map (.inside b.side)) (result.map b.nest) := by
  induction span with
  | stay => exact .stay
  | one => rw [←b.action pick,←b.visit pick]; exact .one
  | delay silent step same _ ih =>
    exact .delay (by rw [b.action pick,silent]; rfl) (by rw [b.visit pick,step]; rfl)
      (Branch.same same b) (ih (Branch.kept same pick))

/-- The right program can match one tick of the left program, using
    the original tick for each of its intervening jumps. -/
def Transfers (p : Checked) (scope : Scope) (rel : σ → τ → Prop) (first : Stepper σ) (second : Stepper τ)
    (tick : Nat) (left : Task) (s : σ) (right : Task) (t : τ) :=
  ∃ reply, Segment second tick right t (action tick left) reply ∧
    Advance p scope rel (Scheduler.visit first tick s left) reply

theorem Transfers.same (act : action tick a = action tick b)
    (eq : Advance p scope rel (Scheduler.visit first tick s a) (Scheduler.visit second tick t b)) :
    Transfers p scope rel first second tick a s b t :=
  ⟨_,act.symm ▸ .one,eq⟩

theorem Transfers.nest (a b : Branch) (eq : a.side = b.side)
    (sel : a.selected tick x) (pick : b.selected tick y)
    (pair : ∀ x y, Tasks p scope x y → Tasks p scope (a.place x) (b.place y))
    (span : Transfers p scope rel first second (tick/2) x s y t) :
    Transfers p scope rel first second tick (a.place x) s (b.place y) t := by
  obtain ⟨reply,moves,final⟩ := span
  refine ⟨reply.map b.nest,?_,?_⟩
  · rw [a.action sel,eq]
    exact moves.nest pick
  · rw [a.visit sel]
    apply Results.map final
    intro l r h
    exact ⟨pair _ _ h.1,h.2⟩

end Vive.Compiler.Correspondence.Scheduling
