-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Cursor

/-! A span ending in LF advances the file cursor by its encoded
    width and its count of LF characters. The destination is again
    one of the indexed physical row boundaries. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Row Cursor)
open Text (Suffix width)

def boundary (xs : List Char) := xs = [] ∨ xs.getLast? = some '\n'

def crossed (c : Cursor) (xs : List Char) : Cursor := ⟨c.byte + width xs,c.number + xs.count '\n'⟩

private theorem rest_boundary (h : (part ++ '\n' :: tail).getLast? = some '\n') : boundary tail := by
  rcases List.eq_nil_or_concat tail with rfl | ⟨pre,c,rfl⟩
  · exact .inl rfl
  rw [List.concat_eq_append,←List.cons_append,←List.append_assoc,List.getLast?_append] at h
  exact .inr (by simpa [List.concat_eq_append] using h)

private theorem firstLF (h : xs.getLast? = some '\n') :
    ∃ part rest, xs = part ++ '\n' :: rest ∧ '\n' ∉ part ∧ boundary rest := by
  obtain ⟨part,rest,src,clean,lf⟩ := Unicode.FirstLine.exists xs
  rcases lf with rfl | newline
  · rw [src,List.append_nil] at h
    exact (clean (List.mem_of_getLast? h)).elim
  · cases rest with
    | nil => contradiction
    | cons c cs =>
      cases Option.some.inj newline
      exact ⟨part,cs,src,clean,rest_boundary (src ▸ h)⟩

private theorem cross_one (src : File.CursorAt text cur) (h : Suffix text cur.byte (part ++ '\n' :: tail))
    (noLF : '\n' ∉ part) : File.CursorAt text (row text cur part).after := by
  have first : Unicode.FirstLine (part ++ '\n' :: tail) part ('\n'::tail) := ⟨rfl,noLF,.inr rfl⟩
  rw [←File.cursor_row h first]
  exact src.next (File.start_lt h (by simp))

theorem CursorAt.cross (src : File.CursorAt text cur) (h : Suffix text cur.byte (front ++ tail)) (lf : boundary front) :
    File.CursorAt text (crossed cur front) := by
  rcases lf with rfl | last
  · exact src
  obtain ⟨part,rest,split_,clean,nextLF⟩ := firstLF last
  have shorter : rest.length < front.length := by rw [split_]; simp; omega
  rw [split_,List.append_assoc,List.cons_append] at h
  have row_ := cross_one src h clean
  have here := row_.cross h.advance.tail nextLF
  rw [split_]
  have no : part.count '\n' = 0 := List.count_eq_zero.mpr clean
  have b : '\n'.utf8Size = 1 := rfl
  simpa [row,Row.after,crossed,no,b,List.count_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using here
termination_by front.length

end ViveProofs.CoreSyntax.File
