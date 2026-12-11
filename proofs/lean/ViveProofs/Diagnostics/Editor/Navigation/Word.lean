-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Relative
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
theorem before_exact {text : String} (origin : text.toList = front ++ rest) :
    (Document.parse path text).before (point front) =
      (String.mk (word front),point (dropEnd referenceChar front)) := by
  let d := Document.parse path text
  let stop := Document.offset d.map (point front)
  let first := takeRightWhileAux d.map.source 0 referenceChar stop
  change (d.map.source.extract first stop,d.map.position first) = _
  dsimp only [first,stop,d]
  rw [(Position.doc ..).2,Position.inverted origin,Position.mapSource]
  have h : Suffix text 0 (front ++ rest) := origin ▸ Suffix.start text
  let initial := dropEnd referenceChar front
  have from_ : takeRightWhileAux text 0 referenceChar ⟨width front⟩ = ⟨width initial⟩ := by
    simpa using h.takeRightWhile_pos referenceChar
  have split : text.toList = initial ++ (word front ++ rest) := by
    simpa [initial,←List.append_assoc,split_word] using origin
  have names : Suffix text (width initial) (word front ++ rest) := ⟨initial,String.ext split,rfl⟩
  have len : width front = width initial + width (word front) := by
    rw [←ViveProofs.Text.width_append,split_word]
  rw [from_,Position.positioned split,len,names.extract]

theorem before {text : String} (origin : text.toList = front ++ rest) :
    ((Document.parse path text).before (point front)).1 = String.mk (word front) :=
  congrArg Prod.fst (before_exact origin)

def name {t : Vive.Surface.Token} (src : Spelling text t) :=
  String.mk (word (src.rows ++ src.before ++ t.text.toList))

theorem at_token (src : Spelling text t) : ((Document.parse path text).before src.area.end).1 = name src := by
  rw [src.segment]
  exact before src.exact_


end Navigation

end ViveProofs.Diagnostics.Editor
