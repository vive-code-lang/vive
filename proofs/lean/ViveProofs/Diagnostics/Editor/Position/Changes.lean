-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Slices
import ViveProofs.Text.LineEndings

/-! Full and ranged editor changes computed directly from the incoming source scalars. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position
open Vive.Editor
open ViveProofs.Text (Suffix width)

open Lean.Lsp (TextDocumentContentChangeEvent)
open ViveProofs.Text.LineEndings (normalize)

/-- Interpret one change on scalars. Both endpoints refer to the
    source before this edit; CRLF normalization acts on its new text. -/
def change (source : List Char) : TextDocumentContentChangeEvent → List Char
  | .fullChange text => normalize text.toList
  | .rangeChange range text => (divide source range.start).left ++ normalize text.toList ++ (divide source range.end).right

def changed (source : String) (edits : Array TextDocumentContentChangeEvent) :=
  String.mk (edits.toList.foldl change source.toList)

theorem change_exact (s : String) (edit : TextDocumentContentChangeEvent) :
    Document.applyChange (Document.fileMap s) edit = Document.fileMap (String.mk (change s.toList edit)) := by
  cases edit with
  | fullChange text => rw [Document.applyChange,ViveProofs.Text.LineEndings.exact_];rfl
  | rangeChange r text =>
    let map := Document.fileMap s
    change Document.fileMap (s.extract 0 (Document.offset map r.start) ++ text.crlfToLf ++
      s.extract (Document.offset map r.end) s.endPos) = _
    rw [(slices s r.start).1,(slices s r.end).2,ViveProofs.Text.LineEndings.exact_]
    rfl

theorem replacement (pre old tail : List Char) (text : String) :
    change (pre ++ old ++ tail) (.rangeChange (segment pre old) text) = pre ++ normalize text.toList ++ tail := by
  simp only [change,segment,divide_point]
  rw [List.append_assoc pre old,divide_point]

private theorem each (s : String) (edits : List TextDocumentContentChangeEvent) :
    edits.foldl Document.applyChange (Document.fileMap s) = Document.fileMap (String.mk (edits.foldl change s.toList)) := by
  induction edits generalizing s with
  | nil => rfl
  | cons e rest ih => rw [List.foldl_cons,change_exact,ih];rfl

/-- All client edits, in their supplied order. Each edit's endpoints
    refer to the result of the preceding edits. -/
theorem changes_exact (s : String) (edits : Array TextDocumentContentChangeEvent) :
    Document.applyChanges edits (Document.fileMap s) = Document.fileMap (changed s edits) := by
  unfold Document.applyChanges changed
  rw [←Array.foldl_toList,each]

theorem token_edit (src : Spelling text t) :
    change text.toList (.rangeChange src.area repl) = src.rows ++ src.before ++ normalize repl.toList ++ src.rest := by
  rw [src.segment,src.exact_,replacement]


end Position

end ViveProofs.Diagnostics.Editor
