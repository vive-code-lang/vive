-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Execution

/-! For a deterministic external service the relational C semantics
    coincides with running the executable interpreter until return. -/
namespace ViveProofs.Renderer.Hosted
open Vive.C.Scalar Vive.C.Scalar.Foreign
variable {u : Vive.C.TranslationUnit} {service : Service σ} {st final : σ} {src dst : Program.State}

theorem replay_step {effect_ : BlockEffect} :
    Step (responses service) effect_ st dst final ↔ effect_.run service st = (dst,final) := by
  constructor
  · intro step_
    cases step_ with
    | pure h => rw [h]; rfl
    | query h reply => unfold responses at reply; simp [h,BlockEffect.run,reply]
  · intro fired
    cases effect_ with
    | pure next => cases fired; exact .pure rfl
    | query q =>
      cases resp : service q.symbol q.arguments st with
      | mk r t =>
        simp only [BlockEffect.run,resp] at fired
        cases fired
        exact .query rfl resp

theorem replay_of_run (ran : Run u (responses service) src st ok dest final) :
    ∃ n, run u.definitions service n (src,st) = (.returned ok dest,final) := by
  induction ran with
  | done => exact ⟨0,rfl⟩
  | step first _ ih =>
    obtain ⟨n,more⟩ := ih
    exact ⟨n+1,by rw [run,replay_step.mp first,more]⟩

theorem run_of_replay (fired : run u.definitions service n (src,st) = (.returned ok dest,final)) :
    Run u (responses service) src st ok dest final := by
  induction n generalizing src st with
  | zero => cases fired; exact .done
  | succ n ih =>
    cases src with
    | returned => cases fired; exact .done
    | undefined => simp [run] at fired
    | running w cur stack =>
      cases hit : (effect u.definitions w cur stack).run service st with
      | mk next state =>
        rw [run,hit] at fired
        exact .step (replay_step.mpr hit) (ih fired)

theorem replay_iff : Run u (responses service) src st ok dest final ↔
    ∃ n, run u.definitions service n (src,st) = (.returned ok dest,final) :=
  ⟨replay_of_run, fun ⟨_,h⟩ => run_of_replay h⟩

theorem replay_prefix (fired : run u.definitions service n (src,st) = (dst,final)) :
    Prefix u (responses service) src st dst final := by
  induction n generalizing src st with
  | zero => cases fired; exact .empty
  | succ n ih =>
    cases src with
    | returned | undefined => cases fired; exact .empty
    | running w cur stack =>
      cases hit : (effect u.definitions w cur stack).run service st with
      | mk next state =>
        rw [run,hit] at fired
        exact .step (replay_step.mpr hit) (ih fired)

end ViveProofs.Renderer.Hosted
