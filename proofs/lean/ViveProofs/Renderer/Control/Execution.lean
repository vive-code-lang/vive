-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Control.Provider

/-! The same projection preserves all finite runs with a relational
    provider, including the request and final provider state. -/
namespace ViveProofs.Renderer.Control
open Vive.C.Scalar Vive.C.Scalar.Control
open Vive.C.Scalar.Foreign (Host Step Execution ExecutionWith BlockEffect)
variable {host : Host σ} {s t : σ} {raw out : Program.State} {a : BlockEffect}
variable {store : Store}

theorem forward (h : Step host a s out t) : Step host (convert a) s (logical out) t := by
  cases h with
  | pure fired => exact .pure (by rw [fired];rfl)
  | @query q _ _ emitted reply =>
    exact .query (q := query q) (by rw [emitted]; rfl) reply

theorem backward (h : Step host (convert a) s out t) : ∃ r, Step host a s r t ∧ logical r = out := by
  cases h with
  | pure fired =>
    cases a with
    | pure state => exact ⟨state,.pure rfl,BlockEffect.pure.inj fired⟩
    | query => cases fired
  | query emitted reply =>
    cases a with
    | query q =>
      cases BlockEffect.query.inj emitted
      exact ⟨_,.query rfl reply,rfl⟩
    | pure => cases emitted

abbrev Physical (xs : List String) (host : Host σ) := ExecutionWith xs host (Worker.physical xs)

theorem mapped (ran : Physical xs host raw s flag store t) : Execution xs host (logical raw) s flag store t := by
  induction ran with
  | done => exact .done
  | step one _ more => exact .step (by rw [effect]; exact forward one) more

private theorem observed (ran : Execution xs host out s flag store t) (eq : out = logical raw) :
    Physical xs host raw s flag store t := by
  induction ran generalizing raw with
  | done => cases (returned raw).mp eq.symm; exact .done
  | step one _ more =>
    cases raw with
    | undefined | returned => cases eq
    | running w cur parents =>
      cases eq
      rw [effect] at one
      obtain ⟨_,rawStep,paired⟩ := backward one
      exact .step rawStep (more paired.symm)

theorem execution_iff : Execution xs host (logical raw) s flag store t ↔ Physical xs host raw s flag store t :=
  ⟨fun h => observed h rfl,mapped⟩

theorem linked_iff : Execution xs host (Program.start xs sym init) s flag store t ↔
    Physical xs host (Program.start xs sym init (Worker.physical xs)) s flag store t := by
  rw [initial,execution_iff]

end ViveProofs.Renderer.Control
