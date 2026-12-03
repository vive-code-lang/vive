-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Point
import ViveProofs.Text.Trim

/-! A qualified name or place path is recovered from the original source scalars at the cursor. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open ViveProofs.Text (Suffix width dropEnd)
open Position (point Spelling)
open Substring (takeRightWhileAux)

def word (input : List Char) := (input.reverse.takeWhile referenceChar).reverse

private theorem split_word (front : List Char) : dropEnd referenceChar front ++ word front = front := by
  simp [dropEnd,word,←List.reverse_append]

/-- The complete qualifier before the cursor is the maximal suffix
    of letters, digits, underscores and dots in the source prefix. -/
theorem before {text : String} (origin : text.toList = front ++ rest) :
    ((Document.parse path text).before (point front)).1 = String.mk (word front) := by
  let d := Document.parse path text
  let stop := Document.offset d.map (point front)
  change d.map.source.extract (takeRightWhileAux d.map.source 0 referenceChar stop) stop = _
  dsimp only [stop,d]
  rw [(Position.doc ..).2,Position.inverted origin]
  change text.extract (takeRightWhileAux text 0 referenceChar ⟨width front⟩) ⟨width front⟩ = _
  have h : Suffix text 0 (front ++ rest) := origin ▸ Suffix.start text
  have from_ : takeRightWhileAux text 0 referenceChar ⟨width front⟩ = ⟨width (dropEnd referenceChar front)⟩ := by
    simpa using h.takeRightWhile_pos referenceChar
  rw [from_]
  let initial := dropEnd referenceChar front
  have names : Suffix text (width initial) (word front ++ rest) :=
    ⟨initial,String.ext (by simpa [initial,←List.append_assoc,split_word] using origin),rfl⟩
  have len : width front = width initial + width (word front) := by
    rw [←ViveProofs.Text.width_append,split_word]
  rw [len]
  exact names.extract

def name {t : Vive.Surface.Token} (src : Spelling text t) :=
  String.mk (word (src.rows ++ src.before ++ t.text.toList))

theorem at_token (src : Spelling text t) : ((Document.parse path text).before src.area.end).1 = name src := by
  rw [src.segment]
  exact before src.exact_


end Navigation

end ViveProofs.Diagnostics.Editor
