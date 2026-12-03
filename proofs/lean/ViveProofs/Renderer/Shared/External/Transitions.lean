-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.Execution
import ViveProofs.Renderer.Shared.External.Response

/-! Each fetched C block takes the same step under the two memory
    models. Resolving a worker takes priority over external linkage. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.C.Scalar
open Vive.C.Scalar.Shared (Frame)
open Vive.C.Scalar.Shared.External
open Renderer.Coupling (Joint Corresponds)
variable {texts : List String} {read : Worker.Resolver} {ops : Helpers} {cur : Exit} {w : Worker}
variable {f home : Frame} {outer : List Shared.Saved} {saved : List Program.Saved}

private theorem ordinary (miss : Foreign.offer texts w cur saved read = none) :
    Foreign.effect texts w cur saved ops read = .pure (Program.step texts w cur saved ops read) := by
  unfold Foreign.effect
  cases Program.step texts w cur saved ops read <;> simp [miss]

theorem actions (link : Stack home f cur.store outer saved) :
    Joint (Related home) (effect texts read w f cur outer ops)
      (Foreign.effect texts w (f.project cur) saved ops read) := by
  have local_ (miss : Foreign.offer texts w (f.project cur) saved read = none) :
      Joint (Related home) (.pure (Shared.step read w f cur outer ops))
        (Foreign.effect texts w (f.project cur) saved ops read) := by
    rw [ordinary miss]
    exact .pure (advances link)
  unfold effect
  cases code : w.fetch cur.label with
  | none => exact local_ (by simp [Foreign.offer,Frame.project,code])
  | some block =>
    cases block with
    | ret | transfer => exact local_ (by simp [Foreign.offer,Frame.project,code])
    | call site =>
      simp only []
      cases found : read site.symbol with
      | none =>
        have where_ : w.fetch (f.project cur).label = some (.call site) := code
        rw [Profiles.external where_ found]
        exact offered link
      | some w' =>
        have matched := local_ (by simp [Foreign.offer,Frame.project,code,found,guard])
        simpa only [Shared.step,code,found] using matched

theorem correspondence : Corresponds (Related home) (dispatch texts read) (Foreign.dispatch texts read) := by
  intro _ _ states
  cases states with
  | running link => exact .some (actions link)
  | returned | undefined => exact .none

end ViveProofs.Renderer.Shared.External
