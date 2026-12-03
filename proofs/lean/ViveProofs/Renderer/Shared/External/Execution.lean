-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.External.Export
import ViveProofs.Renderer.Shared.External.Transitions
import ViveProofs.Renderer.Hosted.Replay

/-! Couple executions with the same sequence of host responses.
    A relational host can admit several replies or suspend. With a
    deterministic service the coupling also holds at each fuel. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Service Trace Host)
open Vive.C.Scalar.Shared (Frame)
open Vive.C.Scalar.Shared.External
variable {texts : List String} {read : Worker.Resolver} {host : Host σ} {st final : σ}

theorem runs (states : Related home x y) (service : Service σ) (n : Nat) :
    let direct := run texts service n (x,st) read
    let isolated := Foreign.run texts service n (y,st) read
    Related home direct.1 isolated.1 ∧ direct.2 = isolated.2 := by
  dsimp only
  cases hit : run texts service n (x,st) read with
  | mk next state =>
    obtain ⟨other,last,rel⟩ := Coupling.drive (correspondence (texts := texts) (read := read)) states service hit
    rw [Hosted.run_eq_drive,last]
    exact ⟨rel,rfl⟩

private theorem traced (path : Foreign.ExecutionWith texts host read src st ok out final) :
    Trace (Foreign.dispatch texts read) host src st (.returned ok out) final := by
  induction path with
  | done => exact .refl
  | step take _ ih => exact .step rfl take ih

private theorem complete (path : Trace (Foreign.dispatch texts read) host src st dst final)
    (done : dst = .returned ok out) : Foreign.ExecutionWith texts host read src st ok out final := by
  induction path with
  | refl => cases done; exact .done
  | @step s _ _ _ _ _ _ issued taken _ ih =>
    cases s <;> cases issued
    exact .step taken (ih done)

theorem executed (states : Related (Frame.root size) x y) :
    ExecutionWith texts host read x st ok out final ↔ Foreign.ExecutionWith texts host read y st ok out final := by
  have both : Coupling.Corresponds (Related (Frame.root size)) (dispatch texts read) (Foreign.dispatch texts read) :=
    correspondence
  constructor
  · intro run
    obtain ⟨_,other,equal⟩ := Coupling.trace both states run
    exact complete other (equal.same_result.mp rfl)
  · intro run
    obtain ⟨_,other,equal⟩ := Coupling.trace both.swap states (traced run)
    rw [Related.same_result equal |>.mpr rfl] at other
    exact other

end ViveProofs.Renderer.Shared.External
