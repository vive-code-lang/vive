-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Preamble.Dispatch
import ViveProofs.CoreSyntax.File.Complete

/-! Selection of the Core and scalar paths at the source reader. -/
namespace ViveProofs.CoreSyntax.Preamble
open Vive.Surface.Frame (isModule)

def Scalar (src : List Char) := ¬Framed src ∧ ValueStart src

def Physical (src : List Char) := ¬Framed src ∧ ¬ValueStart src

theorem surface_iff (text : String) : Vive.Source.isSurface text ↔ ValueStart text.toList := value_iff text

theorem scalar_iff (text : String) : (!isModule text && Vive.Source.isSurface text) ↔ Scalar text.toList := by
  simp only [Scalar,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,framed_iff,surface_iff]

theorem physical_iff (text : String) : (!isModule text && !Vive.Source.isSurface text) ↔ Physical text.toList := by
  simp only [Physical,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,framed_iff,surface_iff]

/-- Select the complete physical header and body walks from the
    scalar spelling of the initial source. -/
theorem physical_parse (p : Physical text.toList) : Vive.Source.parse text file = .ok m ↔ File.Complete text file {} m := by
  have both := (physical_iff _).mpr p
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
  exact File.parse_complete both.1 both.2

end ViveProofs.CoreSyntax.Preamble
