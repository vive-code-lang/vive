-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.WordHelpers
import ViveProofs.Renderer.Shift.Helper

/-! The result of every signed shift call in a selected worker. -/
namespace ViveProofs.Renderer.Shift
open Vive.C.Scalar
open SignedShift (Matches)
open Vive.Core.IR (WordWidth)
open Vive.Core.Native
variable {name : String} {w : WordWidth}

abbrev Uses (text name : String) (w : WordWidth) := WordHelpers.Uses text name (.shift w)

def Implements (text name : String) (w : WordWidth) :=
  ∀ (fast : Bool), ∃ f, SignedShift.Parser.read fast name w text = some f ∧
    ∀ x y, f.apply w x y = some (result w x y)

theorem implements (h : Matches name w text) : Implements text name w :=
  fun fast => ⟨_,parsed h fast,helper fast w⟩

theorem image (img : ScalarC.Image p root sym u family) (site : Uses img.definition.text name w) :
    ∃ text ∈ u.declarations, Implements text name w := by
  obtain ⟨text,mem,fn⟩ := WordHelpers.image img site
  exact ⟨text,mem,implements fn⟩

theorem group (g : ScalarC.Group.Image p root sym u notes extra) (selected : f ∈ g.members)
    (site : Uses f.definition.text name w) : ∃ text ∈ u.declarations, Implements text name w := by
  obtain ⟨text,mem,fn⟩ := WordHelpers.group g selected site
  exact ⟨text,mem,implements fn⟩

end ViveProofs.Renderer.Shift
