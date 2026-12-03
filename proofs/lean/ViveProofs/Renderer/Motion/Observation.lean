-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Selected
import ViveProofs.Renderer.Hosted

/-! Each live visible object exists at the same address before
    projecting away the hidden cells. Remove the projection from
    the final source-to-C observation. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar
variable {v : Scoped.View} {s : Store}

theorem read (got : v.cut s i = some x) : s i = some x := by
  unfold Scoped.View.cut Scoped.clip at got
  split at got
  · exact got
  · contradiction

theorem aligned (cut : Workers.Aligned w a (v.cut s) xs) : Workers.Aligned w a s xs := by
  refine ⟨cut.bound,?_⟩
  intro i d from_
  obtain ⟨old,got,ok⟩ := cut.object i d from_
  exact ⟨old,read got,ok⟩

theorem observed (cut : Groups.Represents c obs ok (v.cut s)) : Groups.Represents c obs ok s := by
  obtain ⟨slots,seen,hold,full⟩ := cut
  exact ⟨slots,seen,aligned hold,full⟩

theorem published (cut : Hosted.Represents c obs ok (v.cut s)) : Hosted.Represents c obs ok s := by
  obtain ⟨slots,seen,hold,full⟩ := cut
  exact ⟨slots,seen,aligned hold,full⟩

end ViveProofs.Renderer.Motion
