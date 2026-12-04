-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Service

/-! Every finite trace of a deterministic synchronous service is a
run of the executable driver, including traces ending in a suspended
or terminal machine state. -/
namespace ViveProofs.Renderer.Hosted
open Vive.C.Scalar.Foreign
variable {A R : Type} {move : Dispatch α A R} {service : Service σ A R} {st final : σ} {src dst : α}

theorem replay_step {effect_ : BlockEffect α A R} :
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

theorem drive_of_trace (trace : Trace move (responses service) src st dst final) :
    ∃ n, drive move service n (src,st) = (dst,final) := by
  induction trace with
  | refl => exact ⟨0,rfl⟩
  | step issued taken _ ih =>
    obtain ⟨n,done⟩ := ih
    exact ⟨n+1,by simp only [drive,issued,replay_step.mp taken,done]⟩

theorem trace_of_drive (ran : drive move service n (src,st) = (dst,final)) :
    Trace move (responses service) src st dst final := by
  induction n generalizing src st with
  | zero => cases ran; exact .refl
  | succ n ih =>
    cases hit : move src with
    | none => rw [drive,hit] at ran; cases ran; exact .refl
    | some effect_ =>
      cases fired : effect_.run service st with
      | mk next state =>
        simp only [drive,hit,fired] at ran
        exact .step hit (replay_step.mpr fired) (ih ran)

theorem trace_iff : Trace move (responses service) src st dst final ↔
    ∃ n, drive move service n (src,st) = (dst,final) :=
  ⟨drive_of_trace,fun ⟨_,ran⟩ => trace_of_drive ran⟩

end ViveProofs.Renderer.Hosted
