-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameMarkers
import ViveProofs.CoreSyntax.Frame.Selection
import ViveProofs.Text.Cursor

/-! Identify group markers and individual exit names. -/
namespace ViveProofs.CoreSyntax.Schemas

def marked (c : Char) (w : String) := w.toList.head? = some c

theorem marked_iff {w : String} : w.startsWith (String.singleton c) ↔ marked c w := by
  rw [Text.startsWith_iff,marked,List.head?_eq_some_iff]
  rfl

theorem Chosen.marker (sel : Chosen fs w u) : marked '%' w := by
  obtain ⟨_,form,_⟩ := sel
  exact marked_iff.mp form.1.marker

theorem bound_marker : marked '%' (Vive.Source.frameMarker labels w) ↔ marked '%' w := by
  unfold Vive.Source.frameMarker
  split
  · rfl
  · rename_i selected
    have yes : Vive.Source.hasMarker w '%' := by
      cases v : Vive.Source.hasMarker w '%' <;> simp_all
    cases Vive.Source.frameLabel? (labels[·]?) (w.drop 1)
    · rfl
    · exact iff_of_true (by simp [marked,String.toList]) (marked_iff.mp yes)

theorem bound_literal (off : ¬marked '%' w) : Vive.Source.frameMarker labels w = w := by
  have no : ¬Vive.Source.hasMarker w '%' := mt marked_iff.mp off
  simp [Vive.Source.frameMarker,no]

def fieldName (w : String) := String.mk (w.toList.takeWhile (· != ':'))

end ViveProofs.CoreSyntax.Schemas
