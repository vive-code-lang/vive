-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest.Traversal

/-! Structural guarantees for arbitrary file replies. The manifest
    traversal needs only the return, sequencing and error laws of
    its reader. The state model includes Lean's IO instantiation. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface.Package
open Vive.Surface.Package.Manifest (Access checked load dependencies)

structure Observation (M : Type → Type) [Monad M] [MonadExceptOf IO.Error M] where
  Returns : {α : Type} → M α → α → Prop
  returned : ∀ {α} {x y : α}, Returns (pure x) y → y = x
  then_ : ∀ {α β} {read : M α} {k : α → M β} {y}, Returns (read >>= k) y → ∃ x, Returns read x ∧ Returns (k x) y
  failed : ∀ {α} {e : IO.Error} {v : α}, ¬Returns (throw e) v

def Returns {σ α : Type} (read : EStateM IO.Error σ α) (x : α) := ∃ initial final_, read initial = .ok x final_

def model (σ : Type) : Observation (EStateM IO.Error σ) where
  Returns := Returns
  returned := by
    rintro _ _ _ ⟨_,_,eq⟩
    cases eq
    rfl
  then_ := by
    rintro _ _ read k y ⟨a,b,h⟩
    change EStateM.bind read k a = .ok y b at h
    unfold EStateM.bind at h
    split at h
    · exact ⟨_,⟨a,_,by assumption⟩,⟨_,b,h⟩⟩
    · cases h
  failed := by
    rintro _ _ _ ⟨_,_,h⟩
    cases h

def runtime : Observation IO := model IO.RealWorld

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M]

theorem Observation.check {run : Observation M} (ok : run.Returns (checked action) x) : action = .ok x := by
  cases action with
  | ok a => exact congrArg Except.ok (run.returned ok).symm
  | error msg => exact (run.failed ok).elim

end ViveProofs.Effects.Package.Manifest
