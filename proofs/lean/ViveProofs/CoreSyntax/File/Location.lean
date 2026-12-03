-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Stream
import ViveProofs.Text.Window

/-! The bytes, text and token list of every indexed physical row. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row Cursor)
open Vive.Source (lineTokens)
open Text (width Suffix)
open Unicode (FirstLine Sentence)

structure Authored (text : String) (r : Row) : Prop where
  source : r.slice.str = text
  boundary : LineBoundary text r.slice.startPos.byteIdx r.slice.stopPos.byteIdx
  spelling : ∃ more, Suffix text r.slice.startPos.byteIdx (r.slice.toString.toList ++ more)
  words : ∀ ws, lineTokens r.slice = ws ↔ Sentence r.slice.toString.toList ws
  width : r.slice.stopPos.byteIdx = r.slice.startPos.byteIdx + r.slice.toString.utf8ByteSize

theorem Authored.window (h : Authored text r) :
    Text.window text r.slice.startPos.byteIdx r.slice.toString.toList = r.slice := by
  unfold Text.window
  have span : r.slice.stopPos.byteIdx = r.slice.startPos.byteIdx + Text.width r.slice.toString.toList := h.width
  rw [←span,←h.source]

private theorem authored (h : Suffix text (c : Cursor).byte chars) (line : FirstLine chars part rest) :
    Authored text (row text c part) := by
  have bounds := line.boundary h
  rw [line.split] at h
  have spelling : (row text c part).slice.toString = String.mk part := h.extract
  refine ⟨rfl,bounds,?_,?_,?_⟩ <;> rw [spelling]
  · exact ⟨_,h⟩
  · exact fun _ => Unicode.lineTokens_iff h
  · rfl

theorem Stream.authored (h : Stream text c chars rows stop) (begin_ : Suffix text c.byte chars) :
    ∀ r ∈ rows, Authored text r := by
  induction h with
  | done => simp
  | last _ clean =>
    simp only [List.forall_mem_singleton]
    exact File.authored begin_ (rest := []) ⟨by simp,clean,.inl rfl⟩
  | more clean _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨File.authored begin_ ⟨rfl,clean,.inr rfl⟩,ih begin_.advance.tail⟩

/-- When the row has a following LF, its successor starts on a
    Unicode scalar boundary. -/
theorem Authored.after (h : Authored text r) (lf : r.slice.stopPos.byteIdx < text.utf8ByteSize) :
    ∃ tail, Suffix text r.after.byte tail := by
  obtain ⟨rest,start⟩ := h.spelling
  have after_ : Suffix text r.slice.stopPos.byteIdx rest := by rw [h.width]; exact start.advance
  cases rest with
  | nil => rw [after_.empty] at lf; omega
  | cons c cs =>
    have newline : c = '\n' := (Unicode.byte_is after_ '\n' (by decide)).mp (h.boundary.atEnd lf)
    subst c
    exact ⟨_,after_.tail⟩

theorem Document.index (doc : Document text rows stop) (found : rows[i]? = some r) :
    r.number = i + 1 ∧ Authored text r :=
  ⟨by simpa using doc.trace.index found,Stream.authored doc (Suffix.start text) _ (List.mem_of_getElem? found)⟩

end ViveProofs.CoreSyntax.File
