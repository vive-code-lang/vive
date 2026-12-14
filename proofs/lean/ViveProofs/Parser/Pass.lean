-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass.Recursion

/-! A successful stateful read has an initial state, a result and a
    remaining state. Repetition has a finite derivation of these reads,
    including the final step that decides to stop. -/

namespace ViveProofs.Parser
open Vive.Surface Lean.Order
open scoped Pass.Recursion

variable {σ α β : Type}

def Reads (p : Pass σ α) (s : σ) (a : α) (t : σ) : Prop :=
  p s = .ok a t

theorem finish_iff : Pass.finish p s = .ok (a,t) ↔ Reads p s a t := by
  unfold Reads Pass.finish
  cases p s <;> simp

theorem Frames.lift_iff (m : Except String α) : Reads (liftM m : Pass σ α) s val t ↔ m = .ok val ∧ s = t := by
  cases m with
  | error e =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | ok a =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,e⟩; cases h; cases e; rfl

@[simp] theorem reads_pure (v : α) : Reads (pure v : Pass σ α) s a t ↔ v = a ∧ s = t := by
  change EStateM.Result.ok v s = .ok a t ↔ _
  simp

@[simp] theorem reads_bind (p : Pass σ α) (q : α → Pass σ β) :
    Reads (p >>= q) s b t ↔ ∃ a u, Reads p s a u ∧ Reads (q a) u b t := by
  simp only [Reads, bind, EStateM.bind]
  cases p s <;> simp [and_assoc, exists_and_left]

@[simp] theorem reads_map (f : α → β) (p : Pass σ α) :
    Reads (f <$> p) s b t ↔ ∃ a, Reads p s a t ∧ f a = b := by
  rw [← LawfulMonad.bind_pure_comp, reads_bind]
  simp

@[simp] theorem reads_get : Reads (get : Pass σ σ) s a t ↔ s = a ∧ s = t := by
  exact reads_pure s

@[simp] theorem reads_set : Reads (set u : Pass σ Unit) s () t ↔ u = t := by
  change EStateM.Result.ok () u = .ok () t ↔ _
  simp

@[simp] theorem reads_modify (f : σ → σ) {u : Unit} : Reads (modify f) s u t ↔ f s = t := by
  cases u
  exact reads_set (s := s)

@[simp] theorem reads_discard (p : Pass σ α) {u : Unit} : Reads (discard p) s u t ↔ ∃ a, Reads p s a t := by
  cases u
  change Reads (p >>= fun _ => pure ()) s () t ↔ _
  rw [reads_bind]
  simp

theorem reads_ite (p q : Pass σ α) [Decidable b] :
    Reads (if b then p else q) s x t ↔ (b ∧ Reads p s x t) ∨ (¬ b ∧ Reads q s x t) := by
  split <;> simp_all

/-- Each successful read has the indicated property. -/
def Sound (r : σ → α → σ → Prop) (p : Pass σ α) : Prop :=
  ∀ s a t, Reads p s a t → r s a t

theorem sound_admissible [Inhabited σ] (r : σ → α → σ → Prop) : admissible (Sound r) := by
  apply admissible_pi_apply (fun s (x : EStateM.Result String σ α) => ∀ a t, x = .ok a t → r s a t)
  intro s
  apply admissible_flatOrder
  intro _ _ bad
  cases bad

/-- Consecutive transitions of a parser loop, ending on its first stop. -/
inductive Steps (r : β → σ → ForInStep β → σ → Prop) : β → σ → β → σ → Prop
  | done (stop : r x s (.done y) t) : Steps r x s y t
  | more (first : r x s (.yield y) t) (rest : Steps r y t z u) : Steps r x s z u

theorem Steps.map (steps : Steps r x s y t) (f : ∀ x s b t, r x s b t → q x s b t) :
    Steps q x s y t := by
  induction steps with
  | done stop => exact .done (f _ _ _ _ stop)
  | more next _ ih => exact .more (f _ _ _ _ next) ih

theorem Steps.congr (same : ∀ x s b t, r x s b t ↔ q x s b t) :
    Steps r x s y t ↔ Steps q x s y t :=
  ⟨fun h => h.map (fun x s b t => (same x s b t).mp),
   fun h => h.map (fun x s b t => (same x s b t).mpr)⟩

open Pass.Recursion (loop)

theorem forIn_eq [Inhabited σ] (f : Unit → β → Pass σ (ForInStep β)) (x : β) :
    forIn Lean.Loop.mk x f = loop (f ()) x := rfl

private theorem loop_sound [Inhabited σ] (f : β → Pass σ (ForInStep β)) :
    ∀ x, Sound (Steps (fun b => Reads (f b)) x) (loop f x) := by
  let r := Steps (fun b => Reads (f b))
  apply loop.fixpoint_induct f (fun g => ∀ x, Sound (r x) (g x))
    (admissible_pi_apply (fun x => Sound (r x)) (fun x => sound_admissible (r x)))
  intro g ih x s y t h
  obtain ⟨step, u, first, rest⟩ := (reads_bind ..).mp h
  cases step with
  | done v =>
    obtain ⟨rfl, rfl⟩ := (reads_pure v).mp rest
    exact .done first
  | yield v => exact .more first (ih _ _ _ _ rest)

theorem loop_iff [Inhabited σ] (f : β → Pass σ (ForInStep β)) :
    Reads (loop f x) s y t ↔ Steps (fun b => Reads (f b)) x s y t := by
  refine ⟨loop_sound f x s y t, ?_⟩
  intro trace
  induction trace with
  | done stop =>
    rw [loop, reads_bind]
    exact ⟨_, _, stop, rfl⟩
  | more next _ ih =>
    rw [loop, reads_bind]
    exact ⟨_, _, next, ih⟩

theorem forIn_iff [Inhabited σ] (f : Unit → β → Pass σ (ForInStep β)) :
    Reads (forIn Lean.Loop.mk x f) s y t ↔ Steps (fun b => Reads (f () b)) x s y t :=
  loop_iff (f ())

def next : ForInStep α → α
  | .done a | .yield a => a

theorem Steps.invariant (steps : Steps r x s y t) (P : β → σ → Prop) (begin : P x s)
    (step : ∀ x s y t, P x s → r x s y t → P (next y) t) : P y t := by
  induction steps with
  | done stop => exact step _ _ _ _ begin stop
  | more first _ ih => exact ih (step _ _ _ _ begin first)

end ViveProofs.Parser
