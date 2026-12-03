-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Cross
import ViveProofs.CoreSyntax.Embedded.Opening
import ViveProofs.CoreSyntax.Logical.Dispatch

/-! Both kinds of embedded body resume at an indexed physical
    file row or at its final cursor. This lets the outer reader
    adopt the positions returned by either inner reader. -/
namespace ViveProofs.CoreSyntax
open Vive.Source.Rows (Row Cursor)
open File (CursorAt crossed)
open Text (Suffix width)

namespace Embedded
open Grammar.Lexer (advance tick)
open Vive.Surface (Site)

private theorem positive (xs : List Char) (p : 0 < (site : Site).column) : 0 < (advance site xs).column := by
  induction xs generalizing site with
  | nil => exact p
  | cons x xs ih =>
    rw [Grammar.Lexer.advance_cons]
    apply ih
    unfold tick
    split <;> simp [Site.atPosition]

private theorem boundary (xs : List Char) (p : 0 < (site : Site).column) (edge : (advance site xs).column = 1) :
    File.boundary xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨pre,c,rfl⟩
  · exact .inl rfl
  have h := positive pre p
  simp only [List.concat_eq_append,Grammar.Lexer.advance_append,Grammar.Lexer.advance_cons,Grammar.Lexer.advance_nil,tick] at edge
  split at edge
  · rename_i lf
    exact .inr (by simp [List.concat_eq_append,lf])
  · simp only [Site.atPosition] at edge
    omega

theorem Capture.marker_at (found : Capture head src mode last code)
    (pos : Suffix head.slice.str head.after.byte src) (cur : CursorAt head.slice.str head.after) :
    ∃ c, CursorAt head.slice.str c ∧ c.byte < head.slice.str.utf8ByteSize ∧ c.row head.slice.str = last := by
  obtain ⟨body,tail,gap,braces,trivia,_⟩ := found
  obtain ⟨rest,more,mark⟩ := trivia.endpoint
  rw [braces.split,more,←List.append_assoc] at pos
  simp only [Nat.add_assoc,←Text.width_append,←Grammar.Lexer.advance_append] at mark
  let seen := body ++ gap
  let here := crossed head.after seen
  have stop : CursorAt head.slice.str here := cur.cross pos (boundary seen (show 0 < 1 by decide) mark.1)
  have remaining : Suffix head.slice.str here.byte rest := pos.advance
  obtain ⟨_,part,_,line,token,eq⟩ := mark
  have full : rest ≠ [] := by
    intro empty
    have nil := line.split.symm.trans empty
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp nil
    have u := (Unicode.tokens_iff "").mpr token
    rw [(Unicode.tokens_iff "").mpr Unicode.Sentence.eof] at u
    cases u
  refine ⟨here,stop,File.start_lt remaining full,?_⟩
  rw [File.cursor_row remaining line,eq]
  unfold File.row
  rw [Grammar.Lexer.advance_line]
  simp [here,seen,crossed,firstSite,Row.after,Site.atPosition,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem Capture.resume (found : Capture head src mode last code)
    (pos : Suffix head.slice.str head.after.byte src) (cur : CursorAt head.slice.str head.after) :
    CursorAt head.slice.str last.after := by
  obtain ⟨c,at_,inside,eq⟩ := found.marker_at pos cur
  rw [←eq]
  exact at_.next inside

end Embedded

theorem Logical.Capture.resume (found : Logical.Capture text r code stop) (auth : File.Authored text r)
    (cur : CursorAt text r.after) : CursorAt text stop := by
  have source := congrArg Prod.snd ((Logical.indented_iff auth).mpr found)
  simp only [Vive.Source.Rows.indented,auth.source] at source
  rw [←source]
  exact cur.seekBy _ _

end ViveProofs.CoreSyntax
