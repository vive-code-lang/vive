-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass

/-! Recursive readers and their loops use the least fixed point in the
    flat order on pass results. Its bottom is an error, so every success
    follows from the ordinary recursive equations. The executable calls
    the reader directly. The instances are scoped to parsers that use
    `partial_fixpoint` and keep the usual state and diagnostic types. -/

namespace Vive.Surface.Pass.Recursion
open Lean.Order

scoped instance [Inhabited σ] : PartialOrder (EStateM.Result String σ α) :=
  inferInstanceAs (PartialOrder (FlatOrder (EStateM.Result.error "" default)))

noncomputable scoped instance [Inhabited σ] : CCPO (EStateM.Result String σ α) :=
  inferInstanceAs (CCPO (FlatOrder (EStateM.Result.error "" default)))

scoped instance [Inhabited σ] : PartialOrder (Pass σ α) :=
  inferInstanceAs (PartialOrder (σ → EStateM.Result String σ α))

noncomputable scoped instance [Inhabited σ] : CCPO (Pass σ α) :=
  inferInstanceAs (CCPO (σ → EStateM.Result String σ α))

scoped instance [Inhabited σ] : MonoBind (Pass σ) where
  bind_mono_left := by
    intro _ _ x y f h s
    have related := h s
    change FlatOrder.rel (b := EStateM.Result.error "" default) (x s) (y s) at related
    change FlatOrder.rel (b := EStateM.Result.error "" default) ((x >>= f) s) ((y >>= f) s)
    simp only [bind, EStateM.bind]
    generalize x s = t at *
    generalize y s = u at *
    cases related
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right := by
    intro _ _ x f g h s
    simp only [bind, EStateM.bind]
    cases x s
    · exact h _ _
    · exact FlatOrder.rel.refl

/-- The `while` and `repeat` body in a recursive pass. -/
@[specialize] def loop [Inhabited σ] (f : β → Pass σ (ForInStep β)) (b : β) : Pass σ β := do
  match ← f b with
  | .done b => pure b
  | .yield b => loop f b
partial_fixpoint

theorem loop_mono [Inhabited σ] {f g : β → Pass σ (ForInStep β)} (fg : f ⊑ g) :
    loop f ⊑ loop g := by
  apply loop.fixpoint_induct f (fun x => x ⊑ loop g)
    (fun _ hc h => csup_le hc h)
  intro impl ih b
  conv => rhs; rw [loop]
  apply PartialOrder.rel_trans (MonoBind.bind_mono_left (fg b))
  apply MonoBind.bind_mono_right
  intro step
  cases step with
  | done => exact PartialOrder.rel_refl
  | yield b => exact ih b

scoped instance [Inhabited σ] : ForIn (Pass σ) Lean.Loop Unit where
  forIn _ b f := loop (f ()) b

@[partial_fixpoint_monotone] theorem forIn_mono [PartialOrder γ] [Inhabited σ]
    (b : β) (f : γ → Unit → β → Pass σ (ForInStep β)) (hf : monotone f) :
    monotone (fun k => forIn Lean.Loop.mk b (f k)) :=
  fun _ _ h => loop_mono (hf _ _ h ()) b

end Vive.Surface.Pass.Recursion

