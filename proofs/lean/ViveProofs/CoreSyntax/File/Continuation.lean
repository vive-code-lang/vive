-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Stream
import ViveProofs.CoreSyntax.File.Group

/-! The maximal lexical spans through the first exposed newline determine
    the grouped row and the precise cursor where reading resumes. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row Cursor render openRow)
open Vive.Core.Result (bind_ok)

def Continued (text : String) (r view : Row) (stop : Cursor) :=
  ∃ chars ts, Text.Suffix text r.slice.startPos.byteIdx chars ∧
    Import.Scanned r.slice.startPos.byteIdx (.atPosition r.number 1) 0 chars #[] ts stop ∧
    view = ⟨r.number,(render r.number ts.pop).toSubstring⟩

theorem continued_iff (pos : Authored text r) :
    openRow path r = .ok (view,stop) ↔ Continued text r view stop := by
  unfold openRow Vive.Source.Rows.tokens
  rw [pos.source]
  constructor
  · intro ok
    obtain ⟨⟨ts,_⟩,scan,done⟩ := bind_ok ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    obtain ⟨_,start⟩ := pos.spelling
    exact ⟨_,_,start,Import.scanned start scan,rfl⟩
  · rintro ⟨_,_,start,scan,rfl⟩
    rw [(Import.rowTokens_iff start).mpr scan]
    rfl

theorem Continued.resume (h : Continued text r view stop)
    (pos : Authored text r) (src : CursorAt text r.after) :
    CursorAt text (r.after.advance (r.after.extent stop)) := by
  obtain ⟨_,_,suffix,scan,_⟩ := h
  exact scan.resume suffix pos src

theorem Continued.words (h : Continued text r view stop) : Lexed view := by
  obtain ⟨_,ts,_,_,rfl⟩ := h
  let s := render r.number ts.pop
  have start : Text.Suffix s 0 (s.toList ++ []) := by simpa using Text.Suffix.start s
  have eq : s.toSubstring.toString = s := by
    change s.extract ⟨0⟩ ⟨s.utf8ByteSize⟩ = _
    rw [(Text.Suffix.start s).size,start.extract]
    rfl
  intro ws
  change Vive.Source.tokens s = ws ↔ Unicode.Sentence s.toSubstring.toString.toList ws
  rw [eq]
  exact Unicode.tokens_iff s

end ViveProofs.CoreSyntax.File
