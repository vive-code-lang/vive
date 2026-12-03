-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Spelling
import ViveProofs.Diagnostics.Editor.Position.Units

/-! Compute the exact zero-based UTF-16 range of a token in its source document. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Vive.Surface (Token)
open Lean.Lsp (Range)

theorem coordinate (start : Boundary rows) (copy : text.toList = rows ++ prefix_ ++ rest) :
    (Document.parse path text).pos (rows.count '\n'+1) (prefix_.length+1) =
      ⟨rows.count '\n',width16 prefix_⟩ := by
  rw [List.append_assoc] at copy
  have suf : Suffix text (width rows) (prefix_ ++ rest) := ⟨rows,String.ext copy,rfl⟩
  have head := lineStart start copy
  simp only [Document.pos,(doc ..).2,Nat.add_sub_cancel,atLine head]
  exact congrArg (Lean.Lsp.Position.mk _) (offset prefix_ suf)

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
  unfold Document.stop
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
