-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.External.Program
import ViveProofs.Renderer.Shared.External.Publication
import ViveProofs.Renderer.Shared.Stack
import ViveProofs.Renderer.Hosted.Coupling
import ViveProofs.Renderer.Profiles.Steps

/-! The read values and the invoked symbol agree before the host
    responds. For every reply, writing in the selected branch and
    dropping the adapter's frame gives the same caller state. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Reply)
open Vive.C.Scalar.Shared (Frame)
open Vive.C.Scalar.Shared.External
open Renderer.Coupling (Joint)
variable {f home : Frame} {heap child : Store} {w : Worker B} {site : Invocation} {h : Handler} {r : Reply}
variable {outer : List (Shared.Saved B)} {saved : List (Program.Saved B)}

theorem valid_after (valid : Valid f heap) (run : publish f h r heap = some out) :
    Valid f out ∧ Protects f heap out := by
  refine ⟨⟨valid.distinct,?_⟩,keeps valid run⟩
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp run
  exact fun _ outside => if_neg (Nat.not_lt.mpr outside)

theorem response (link : Stack home f heap outer saved) (shape : Shape h)
    (acq : f.acquire site w.address h.params (fun _ => none) heap = some child) :
    let sub := f.nest site w.address h.params.length
    Related home (resume w f site outer (publish sub h r child) r.ok)
      (Foreign.commit w site (f.view heap) saved (h.finish (sub.view child) r) r.ok) := by
  obtain ⟨ref,valid,stable⟩ := acquired link.valid (Nat.le_refl _) (fun _ _ => rfl) acq
  dsimp only
  rw [←released shape (fits ref) valid]
  cases wrote : publish (f.nest site w.address h.params.length) h r child with
  | none => exact .undefined
  | some next =>
    have callees := Stack.push link ref valid (fun i bound _ => stable i bound)
    exact finish (callees.changed (valid_after valid wrote))

theorem offered (link : Stack home f heap outer saved) :
    Joint (Related home) (Vive.C.Scalar.Shared.External.invoke texts site w f heap outer)
      (Profiles.invoke texts w site (f.view heap) saved) := by
  unfold Vive.C.Scalar.Shared.External.invoke Profiles.invoke
  cases got : Foreign.resolve texts site.symbol with
  | none => exact .pure .undefined
  | some h =>
    simp only [request,Foreign.Handler.request,bind,Option.bind]
    rw [←Shared.prepared (n := h.params.length) link.valid]
    cases served : f.acquire site w.address h.params (fun _ => none) heap with
    | none => exact .pure .undefined
    | some params =>
      simp only [Option.map]
      cases h.capture ((f.nest site w.address h.params.length).view params) with
      | none => exact .pure .undefined
      | some _ => exact .query rfl rfl (fun _ => response link (resolved got) served)

end ViveProofs.Renderer.Shared.External
