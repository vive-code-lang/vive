-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.Text.Compact
import ViveProofs.Text.Window

/-! The lexical extent of an indented body. The first non-indented
    row that starts with a character other than # ends the body.
    Intervening blank and comment rows retain their exact spelling. -/
namespace ViveProofs.CoreSyntax.Logical
open Text (Suffix width window)
open Unicode (FirstLine)
open Vive.Source.Rows (Cursor Row topLevel seek)

def Top : List Char → Prop
  | [] => False
  | c :: _ => c.isWhitespace = false ∧ c ≠ '#'

instance (part : List Char) : Decidable (Top part) := match part with
  | [] => isFalse id
  | _::_ => inferInstanceAs (Decidable (_ ∧ _))

private theorem kept (h : c.isWhitespace = false) : Text.strip (c :: xs) ≠ [] := by
  intro empty
  have eq := Text.squeeze_strip (c :: xs)
  rw [empty] at eq
  simp [Text.squeeze,h] at eq

theorem topLevel_iff (h : Suffix text i (part ++ rest)) : topLevel (window text i part) ↔ Top part := by
  unfold topLevel
  cases part with
  | nil =>
    have no := h.window_trim_empty.mpr (show Text.strip [] = [] from rfl)
    simp [no,Top]
  | cons c cs =>
    rw [h.front_window]
    simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,Top]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · rintro ⟨nws,noncomment⟩
      exact ⟨⟨Bool.eq_false_iff.mpr (mt h.window_trim_empty.mp (kept nws)),nws⟩,noncomment⟩

/-- The extra cursor increment occurs only on a final row without LF.
    That row counts as one physical line and contributes no separator. -/
inductive Span : List Char → List Char → List Char → Nat → Prop where
  | eof : Span [] [] [] 0
  | here (head : FirstLine src part rest) (top : Top part) : Span src [] src 0
  | last (full : part ≠ []) (line : '\n' ∉ part) (nested : ¬ Top part) : Span part part [] 1
  | more (line : '\n' ∉ part) (nested : ¬Top part) (tail : Span rest body after pad) :
      Span (part ++ '\n' :: rest) (part ++ '\n' :: body) after pad

theorem Span.split (h : Span src body tail pad) : src = body ++ tail := by
  induction h <;> simp [*]

theorem Span.past (h : Span src body tail pad) : pad = 0 ∨ tail = [] := by
  induction h <;> simp [*]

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

private theorem at_head (h : Suffix text (c : Cursor).byte src) (full : src ≠ []) (head : FirstLine src part rest) :
    (seek text topLevel c).1 = if Top part then c else (seek text topLevel (File.row text c part).after).1 := by
  rw [seek,dif_pos (File.start_lt h full),File.cursor_row h head]
  have ok : topLevel (File.row text c part).slice ↔ Top part := topLevel_iff (head.split ▸ h)
  by_cases test : Top part
  · simp [test,ok.mpr test]
  · simp [test,mt ok.mp test]

theorem Span.seeks (span : Span src body tail pad) (h : Suffix text (c : Cursor).byte src) :
    (seek text topLevel c).1 = endpoint c body pad := by
  induction span generalizing c with
  | eof =>
    rw [seek,dif_neg (Nat.not_lt.mpr (Nat.le_of_eq h.empty.symm))]
    rfl
  | @here src part rest line top =>
    have full : src ≠ [] := by
      rw [line.split]
      cases part
      · contradiction
      · simp
    rw [at_head h full line,if_pos top]
    rfl
  | @last part full line nested =>
    have head : FirstLine part part [] := ⟨by simp,line,.inl rfl⟩
    rw [at_head h full head,if_neg nested,seek,dif_neg]
    · simp [endpoint,File.row,Row.after,no_count line]
    · rw [h.size]
      change ¬ c.byte + width part + 1 < c.byte + width part
      omega
  | @more part rest body after pad line nested tail ih =>
    have head : FirstLine (part ++ '\n' :: rest) part ('\n' :: rest) := ⟨rfl,line,.inr rfl⟩
    rw [at_head h (by simp) head,if_neg nested,ih h.advance.tail]
    have lf : '\n'.utf8Size = 1 := rfl
    simp [endpoint,lf,no_count line,File.row,Row.after,List.count_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end ViveProofs.CoreSyntax.Logical
