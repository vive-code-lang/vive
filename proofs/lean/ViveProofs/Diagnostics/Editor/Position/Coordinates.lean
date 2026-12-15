-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Spelling
import ViveProofs.Diagnostics.Editor.Position.Input

/-! Compute the exact zero-based UTF-16 range of a token in its source document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token)
open Lean.Lsp (Range)

theorem atScalar (start : Boundary rows) (copy : text.toList = rows ++ prefix_ ++ rest) :
    (Document.fileMap text).atScalar (rows.count '\n'+1) (prefix_.length+1) =
      Text.Coordinates.count (rows ++ prefix_) := by
  have stop := atBoundary .scalar copy
  rw [List.append_assoc] at copy
  simpa only [FileMap.atScalar,Nat.add_sub_cancel,lineOrigin start copy,Text.Coordinates.count,List.length_append]
    using stop

theorem coordinate (start : Boundary rows) (copy : text.toList = rows ++ prefix_ ++ rest) :
    (Document.parse path text).pos (rows.count '\n'+1) (prefix_.length+1) =
      ⟨rows.count '\n',width16 prefix_⟩ := by
  have stop := atScalar start copy
  rw [List.append_assoc] at copy
  simp only [pos_eq,(doc ..).2,stop,Nat.add_sub_cancel,lineOrigin start copy,
    Text.Coordinates.count,width16_append,Nat.add_sub_cancel_left]

namespace Spelling

variable {path text : String} {t : Token} (located : Spelling text t)

def area : Range :=
  ⟨⟨located.rows.count '\n',width16 located.before⟩,
   ⟨located.rows.count '\n',width16 (located.before ++ t.text.toList)⟩⟩

include located in
theorem stored : t.line-1 < (Document.parse path text).map.positions.size := by
  have h := lineStart located.boundary
    (show text.toList = located.rows ++ (located.before ++ t.text.toList ++ located.rest) from by
      simpa [List.append_assoc] using located.exact_)
  rw [located.line,(doc ..).2]
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem start : (Document.parse path text).start t = located.area.start := by
  unfold Document.start
  rw [located.line,located.column]
  exact coordinate located.boundary (rest := t.text.toList ++ located.rest)
    (by simpa [List.append_assoc] using located.exact_)

theorem stop : (Document.parse path text).stop t = located.area.«end» := by
  simp only [Document.stop, Vive.Surface.Token.atEnd, located.single, Vive.Surface.Token.endColumn, located.extent]
  rw [located.line,located.column]
  have count : located.before.length+1+t.text.length = (located.before ++ t.text.toList).length+1 := by
    rw [List.length_append];change _ = located.before.length+t.text.length+1;omega
  rw [count]
  exact coordinate located.boundary (rest := located.rest) (by simpa [List.append_assoc] using located.exact_)

/-- The two zero-based LSP positions enclose exactly the authored
    token, with supplementary scalars contributing two units. -/
theorem span : (Document.parse path text).span (t,t) = located.area := by
  unfold Document.span
  rw [located.start,located.stop]

end Spelling

end Position

end ViveProofs.Diagnostics.Editor
