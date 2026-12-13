-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Inventory
import ViveProofs.Diagnostics.Editor.Navigation.Issued

/-! A successful project load and each subsequent refresh preserve provenance of the installed images. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Returned
open Navigation (Stable)
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def Reviewed (p : Option Project) := ∀ project, p = some project → Admissible project

theorem reviewed (read : Returned (Project.load args) u p v) : Reviewed (some p) := by
  intro _ eq
  cases eq
  exact loaded read

theorem stable : Stable Reviewed := by
  intro p texts path u next v prev ok
  cases p with
  | none => cases (given.mp ok).1; simp [Reviewed]
  | some p =>
    obtain ⟨q,_,run,ok⟩ := then_.mp ok
    cases (given.mp ok).1
    intro _ eq
    cases eq
    exact ((prev p rfl).refresh run).2

end Projects

end ViveProofs.Diagnostics.Editor
