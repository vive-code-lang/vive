-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.CoreSyntax.Logical.Step

/-! An indented body in the lexical input ends at the next
    top-level row or the end of the file. -/
namespace ViveProofs.CoreSyntax.Logical
open Text (Suffix width)
open Unicode (FirstLine)
open Vive.Source.Rows (Cursor Row topLevel seek seekBy endIndented)

/-- A final row without LF still advances the physical cursor. -/
inductive Span : List Char → List Char → List Char → Nat → Prop where
  | eof : Span [] [] [] 0
  | here (head : FirstLine src part rest) (top : Top part) : Span src [] src 0
  | last (full : part ≠ []) (line : '\n' ∉ part) (nested : ¬ Top part) : Span part part [] 1
  | more (line : '\n' ∉ part) (nested : ¬Top part)
      (tail : Span rest body after pad) : Span (part ++ '\n' :: rest) (part ++ '\n' :: body) after pad

theorem Span.split (h : Span src body tail pad) : src = body ++ tail := by
  induction h <;> simp [*]

theorem Span.past (h : Span src body tail pad) : pad = 0 ∨ tail = [] := by
  induction h <;> simp [*]

theorem Span.padded (h : Span src body tail pad) : pad = 0 ∨ pad = 1 := by induction h <;> simp [*]

theorem Span.exists (src : List Char) : ∃ body tail pad, Span src body tail pad := by
  by_cases empty : src = []
  · subst src; exact ⟨_,_,_,.eof⟩
  obtain ⟨part,rest,head⟩ := FirstLine.exists src
  by_cases top : Top part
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
    obtain ⟨_,_,_,more⟩ := Span.exists cs
    rw [split]
    exact ⟨_,_,_,.more clean top more⟩
termination_by src.length

def endpoint (c : Cursor) (body : List Char) (pad : Nat) : Cursor :=
  ⟨c.byte + width body + pad,c.number + body.count '\n' + pad⟩

private theorem no_count (n : '\n' ∉ xs) : (xs : List Char).count '\n' = 0 := List.count_eq_zero.mpr n

private theorem here (h : Suffix text (c : Cursor).byte src) (head : FirstLine src part rest) (top : Top part) :
    endIndented text c = c := by
  have full : src ≠ [] := by
    rw [head.split]
    cases part
    · exact top.1.elim
    · simp
  have shown : topLevel (File.row text c part).slice := (topLevel_iff (head.split ▸ h)).mpr top
  rw [endIndented,seek,seekBy,dif_pos (File.start_lt h full),File.cursor_row h head]
  dsimp only
  rw [if_pos shown]

private theorem passed (h : Suffix text (c : Cursor).byte src) (full : src ≠ []) (head : FirstLine src part rest)
    (nested : ¬ Top part) : endIndented text c = endIndented text (File.row text c part).after := by
  have skip : ¬ topLevel (File.row text c part).slice := mt (topLevel_iff (head.split ▸ h)).mp nested
  rw [endIndented,seek,seekBy,dif_pos (File.start_lt h full),File.cursor_row h head]
  dsimp only
  rw [if_neg skip]
  rfl

theorem Span.seeks (span : Span src body tail pad) (h : Suffix text (c : Cursor).byte src) :
    endIndented text c = endpoint c body pad := by
  induction span generalizing c with
  | eof =>
    rw [endIndented,seek,seekBy,dif_neg (Nat.not_lt.mpr (Nat.le_of_eq h.empty.symm))]
    rfl
  | here line top => exact Logical.here h line top
  | @last part full line nested =>
    have head : FirstLine part part [] := ⟨by simp,line,.inl rfl⟩
    rw [passed h full head nested,endIndented,seek,seekBy,dif_neg]
    · simp [endpoint,File.row,Row.after,no_count line]
    · rw [h.size]
      change ¬ c.byte + width part + 1 < c.byte + width part
      omega
  | @more part rest body after pad line nested next ih =>
    have head : FirstLine (part ++ '\n' :: rest) part ('\n' :: rest) := ⟨rfl,line,.inr rfl⟩
    rw [passed h (by simp) head nested,ih h.advance.tail]
    have lf : '\n'.utf8Size = 1 := rfl
    simp [endpoint,lf,no_count line,File.row,Row.after,List.count_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end ViveProofs.CoreSyntax.Logical
