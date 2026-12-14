-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  exact marked_iff.mp form.marker

def fieldName (w : String) := String.mk (w.toList.takeWhile (· != ':'))

end ViveProofs.CoreSyntax.Schemas
