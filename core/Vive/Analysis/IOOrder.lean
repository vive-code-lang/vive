-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Logical order for recursive filesystem readers. The least outcome
    is a designated failure, so successful reads have finite executions. -/
namespace Vive.Analysis.IOOrder
open Lean.Order

abbrev Result (α : Type) := EStateM.Result IO.Error IO.RealWorld α

def least : Result α := .error (IO.userError "") ()

scoped instance : PartialOrder (Result α) := inferInstanceAs (PartialOrder (FlatOrder (least : Result α)))
noncomputable scoped instance : CCPO (Result α) := inferInstanceAs (CCPO (FlatOrder (least : Result α)))

scoped instance : PartialOrder (IO α) := inferInstanceAs (PartialOrder (IO.RealWorld → Result α))
noncomputable scoped instance : CCPO (IO α) := inferInstanceAs (CCPO (IO.RealWorld → Result α))

private theorem compare {x y : Result α} (h : x ⊑ y) : x = y ∨ x = least := by cases h <;> simp

scoped instance : MonoBind IO where
  bind_mono_left {_} {_} {a₁} {a₂} {f} h := by
    intro state
    change EStateM.bind a₁ f state ⊑ EStateM.bind a₂ f state
    rcases compare (h state) with same | empty
    · simp only [EStateM.bind,same]
      exact .refl
    · simp only [EStateM.bind,empty,least]
      constructor
  bind_mono_right {_} {_} {a} {f₁} {f₂} h := by
    intro state
    change EStateM.bind a f₁ state ⊑ EStateM.bind a f₂ state
    unfold EStateM.bind
    cases a state with
    | ok x s => exact h x s
    | error => exact .refl

theorem success (post : IO.RealWorld → α → IO.RealWorld → Prop) :
    admissible (fun action : IO α => ∀ start value stop, action start = .ok value stop → post start value stop) := by
  let valid := fun start (result : Result α) => ∀ value stop, result = .ok value stop → post start value stop
  apply admissible_pi_apply valid
  intro state
  apply admissible_flatOrder
  intro _ _ h
  cases h

end Vive.Analysis.IOOrder
