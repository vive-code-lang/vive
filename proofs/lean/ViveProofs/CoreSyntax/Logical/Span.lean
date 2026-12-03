-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.CoreSyntax.Logical.Step

/-! The lexical extent of an indented body. The next exposed top-level
    row ends it. Blank rows and multiline comments keep their spelling. -/
namespace ViveProofs.CoreSyntax.Logical
open Text (Suffix width)
open Unicode (FirstLine)
open Vive.Source.Rows (Cursor Row indentStep seekBy endIndented)

/-- Pending rows start inside a comment. The extra cursor increment
    occurs only on a final row without LF. -/
inductive SpanFrom : Nat → List Char → List Char → List Char → Nat → Prop where
  | eof : SpanFrom n [] [] [] 0
  | here (head : FirstLine src part rest) (top : Ready n part) : SpanFrom n src [] src 0
  | last (full : part ≠ []) (line : '\n' ∉ part) (nested : ¬ Ready n part) : SpanFrom n part part [] 1
  | more (line : '\n' ∉ part) (nested : ¬Ready n part) (next : Carry n part ('\n' :: rest) k)
      (tail : SpanFrom k rest body after pad) : SpanFrom n (part ++ '\n' :: rest) (part ++ '\n' :: body) after pad

abbrev Span := SpanFrom 0

theorem SpanFrom.split (h : SpanFrom n src body tail pad) : src = body ++ tail := by
  induction h <;> simp [*]

theorem SpanFrom.past (h : SpanFrom n src body tail pad) : pad = 0 ∨ tail = [] := by
  induction h <;> simp [*]

theorem SpanFrom.padded (h : SpanFrom n src body tail pad) : pad = 0 ∨ pad = 1 := by induction h <;> simp [*]

theorem SpanFrom.exists (n : Nat) (src : List Char) : ∃ body tail pad, SpanFrom n src body tail pad := by
  by_cases empty : src = []
  · subst src; exact ⟨_,_,_,.eof⟩
  obtain ⟨part,rest,head⟩ := FirstLine.exists src
  by_cases top : Ready n part
  · exact ⟨_,_,_,.here head top⟩
  obtain ⟨split,clean,end_⟩ := head
  cases rest with
  | nil =>
    simp only [List.append_nil] at split
    subst src
    exact ⟨_,_,_,.last empty clean top⟩
  | cons c cs =>
    have eq : c = '\n' := by simpa using end_
    subst c
    have smaller : cs.length < src.length := by rw [split]; simp; omega
    obtain ⟨k,next⟩ := Carry.exists n part ('\n' :: cs)
    obtain ⟨_,_,_,more⟩ := SpanFrom.exists k cs
    rw [split]
    exact ⟨_,_,_,.more clean top next more⟩
termination_by src.length

theorem Span.exists (src : List Char) : ∃ body tail pad, Span src body tail pad := SpanFrom.exists 0 src

def endpoint (c : Cursor) (body : List Char) (pad : Nat) : Cursor :=
  ⟨c.byte + width body + pad,c.number + body.count '\n' + pad⟩

private theorem no_count (n : '\n' ∉ xs) : (xs : List Char).count '\n' = 0 := List.count_eq_zero.mpr n

private theorem here (h : Suffix text (c : Cursor).byte src) (head : FirstLine src part rest) (top : Ready n part) :
    (seekBy text indentStep c n).1 = c := by
  have full : src ≠ [] := by
    rw [head.split]
    cases part
    · exact top.2.1.elim
    · simp
  rw [seekBy,dif_pos (File.start_lt h full),File.cursor_row h head]
  dsimp only
  rw [(indent_ready (head.split ▸ h)).mpr top]

private theorem passed (h : Suffix text (c : Cursor).byte src) (full : src ≠ []) (head : FirstLine src part rest)
    (retained : ¬ Ready n part) (next : Carry n part rest k) :
    (seekBy text indentStep c n).1 = (seekBy text indentStep (File.row text c part).after k).1 := by
  rw [seekBy,dif_pos (File.start_lt h full),File.cursor_row h head]
  dsimp only
  rw [(indent_carry (head.split ▸ h)).mpr ⟨retained,next⟩]

theorem SpanFrom.seeks (span : SpanFrom n src body tail pad) (h : Suffix text (c : Cursor).byte src) :
    (seekBy text indentStep c n).1 = endpoint c body pad := by
  induction span generalizing c with
  | eof =>
    rw [seekBy,dif_neg (Nat.not_lt.mpr (Nat.le_of_eq h.empty.symm))]
    rfl
  | here line top => exact Logical.here h line top
  | @last part n full line nested =>
    have head : FirstLine part part [] := ⟨by simp,line,.inl rfl⟩
    obtain ⟨_,k⟩ := Carry.exists n part []
    rw [passed h full head nested k,seekBy,dif_neg]
    · simp [endpoint,File.row,Row.after,no_count line]
    · rw [h.size]
      change ¬ c.byte + width part + 1 < c.byte + width part
      omega
  | @more part n rest k body after pad line nested carry next ih =>
    have head : FirstLine (part ++ '\n' :: rest) part ('\n' :: rest) := ⟨rfl,line,.inr rfl⟩
    rw [passed h (by simp) head nested carry,ih h.advance.tail]
    have lf : '\n'.utf8Size = 1 := rfl
    simp [endpoint,lf,no_count line,File.row,Row.after,List.count_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem Span.seeks (span : Span src body tail pad) (h : Suffix text (c : Cursor).byte src) :
    endIndented text c = endpoint c body pad := SpanFrom.seeks span h

end ViveProofs.CoreSyntax.Logical
