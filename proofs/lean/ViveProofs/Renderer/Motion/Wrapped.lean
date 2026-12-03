-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Called
import ViveProofs.Renderer.Motion.Parameters
import ViveProofs.Renderer.Profiles.Wrapped

/-! The wrapper publishes the same parameter cell through its
    output pointer. The private memoized words stay in the worker. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Vive.C.Scalar.Scoped (frame)
open Profiles (entered)
variable {h c : Worker} {a : Adapter}

theorem fits (u : Units hs cs) (p : Pair h c (providers hs)) (range : Carried a args) : Profiles.FitsWrapper hs cs h c a args := by
  refine ⟨called p,?_⟩
  intro calls _ provider s t i caller b out
  have valid := arguments p (parameters calls range)
  have start : Profiles.Driver.Together (Coupled (providers hs) (frame h c)) (entered c args,s) (entered h args,s) := by
    unfold entered
    rw [←Scoped.allocation p.extends_]
    exact ⟨⟨frames p .empty (allocated p valid),Peeling.fresh h args⟩,rfl⟩
  rw [Profiles.complete,Profiles.complete]
  constructor
  · rintro ⟨flag,store,run_,wrote⟩
    refine ⟨flag,(frame h c).cut store,(Profiles.Driver.returns_iff provider (system u) start).mpr ⟨_,rfl,run_⟩,?_⟩
    rwa [finish calls]
  · rintro ⟨flag,store,run_,wrote⟩
    obtain ⟨last,rfl,done⟩ := (Profiles.Driver.returns_iff provider (system u) start).mp run_
    rw [finish calls] at wrote
    exact ⟨flag,last,done,wrote⟩

end ViveProofs.Renderer.Motion
