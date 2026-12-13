-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Index
import ViveProofs.CoreSyntax.Logical.Step
import ViveProofs.Grammar.Lexer.Parentheses
import ViveProofs.Grammar.Lexer.Locations
import ViveProofs.Text.Cursor

/-! An indented body in the lexical input ends at the next
    top-level row or the end of the file. -/
namespace ViveProofs.CoreSyntax.Logical
open Text (Suffix width)
open Unicode (FirstLine)
open Vive.Source.Rows (Cursor Row topLevel seekBy nesting bodyStep bodyEnd)

open Vive.Surface.Frame.Logical.Rows (depthAfter)

private theorem closed (ts : List Vive.Surface.Token) (free : ∀ t ∈ ts, t.text ≠ "(") :
    ts.foldl (fun n t => depthAfter t.text n) 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have first : depthAfter t.text 0 = 0 := by simp [depthAfter,free t (by simp)]
    simp only [List.foldl_cons,first]
    exact ih (fun x m => free x (.tail _ m))

/-- The shortcut for rows without an opener agrees with the depth of
    their lexical tokens. Quotes and comments never introduce parentheses. -/
theorem nesting_eq {text : String} {ts : Array Vive.Surface.Token} (scan : Grammar.Lexer.Scan "" (.atPosition 1 1) text.toList (.ok ts.toList)) :
    nesting text.toSubstring depth = ts.foldl (fun n t => depthAfter t.text n) depth := by
  unfold nesting
  have same : text.toSubstring.toString = text := by
    have all : Suffix text 0 (text.toList ++ []) := by simpa using Text.Suffix.start text
    have eq : text.toSubstring = Text.window text 0 text.toList := by
      simp [Text.window,String.toSubstring,Text.width,String.endPos]; rfl
    rw [eq,all.window_string]; rfl
  rw [same]
  split
  · rename_i quick
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at quick
    obtain ⟨rfl,none⟩ := quick
    rw [←Array.foldl_toList]
    symm; apply closed
    obtain ⟨body,eq,all⟩ := scan.locations
    intro t seen open_
    rw [eq] at seen
    rcases List.mem_append.mp seen with here | eof
    · obtain ⟨pre,rest,src,_⟩ := (all _ here).source
      have present : '(' ∈ text.toList := by
        rw [src,open_]
        exact List.mem_append_right pre (List.mem_append_left rest (by decide))
      exact (Text.contains_false text '(').mp none present
    · rw [List.mem_singleton.mp eof] at open_
      exact (by decide : "<eof>" ≠ "(") open_
  · cases fast : text.toSubstring.foldl Vive.Source.Rows.countPlain (some depth) with
    | none => rw [Grammar.Lexer.lex_ok_iff.mpr scan]
    | some n =>
      change text.foldl _ _ = _ at fast
      rw [String.foldl,Text.Suffix.foldl (i := 0) (Text.Suffix.start text)] at fast
      rw [←Array.foldl_toList]
      exact (Grammar.Lexer.Parentheses.projection scan rfl fast).symm

private theorem nested_window (h : Suffix s i (part ++ rest)) :
    nesting (Text.window s i part) depth = nesting (String.mk part).toSubstring depth := by
  have full : Suffix (String.mk part) 0 (part ++ []) := by simpa using Text.Suffix.start (String.mk part)
  have win : (String.mk part).toSubstring = Text.window (String.mk part) 0 part := by simp [Text.window,String.toSubstring,Text.width,String.endPos]; rfl
  rw [win]
  simp only [nesting,Substring.contains,h.any_window,full.any_window,h.foldl_window,full.foldl_window,
    h.window_string,full.window_string]

/-- A final row without LF still advances the physical cursor. -/
inductive Span : Nat → List Char → List Char → List Char → Nat → Prop where
  | eof : Span depth [] [] [] 0
  | here (head : FirstLine src part rest) (top : Top part) : Span 0 src [] src 0
  | last (full : part ≠ []) (line : '\n' ∉ part) (nested : ¬ (depth = 0 ∧ Top part)) : Span depth part part [] 1
  | more (line : '\n' ∉ part) (nested : ¬ (depth = 0 ∧ Top part))
      (tail : Span (nesting (String.mk part).toSubstring depth) rest body after pad) : Span depth (part ++ '\n' :: rest) (part ++ '\n' :: body) after pad

theorem Span.split (h : Span depth src body tail pad) : src = body ++ tail := by
  induction h <;> simp [*]

theorem Span.past (h : Span depth src body tail pad) : pad = 0 ∨ tail = [] := by
  induction h <;> simp [*]

theorem Span.padded (h : Span depth src body tail pad) : pad = 0 ∨ pad = 1 := by induction h <;> simp [*]

theorem Span.exists (depth : Nat) (src : List Char) : ∃ body tail pad, Span depth src body tail pad := by
  by_cases empty : src = []
  · subst src; exact ⟨_,_,_,.eof⟩
  obtain ⟨part,rest,head⟩ := FirstLine.exists src
  by_cases top : depth = 0 ∧ Top part
  · obtain ⟨rfl,mark⟩ := top; exact ⟨_,_,_,.here head mark⟩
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
    obtain ⟨_,_,_,more⟩ := Span.exists (nesting (String.mk part).toSubstring depth) cs
    rw [split]
    exact ⟨_,_,_,.more clean top more⟩
termination_by src.length

def endpoint (c : Cursor) (body : List Char) (pad : Nat) : Cursor :=
  ⟨c.byte + width body + pad,c.number + body.count '\n' + pad⟩

private theorem no_count (n : '\n' ∉ xs) : (xs : List Char).count '\n' = 0 := List.count_eq_zero.mpr n

private theorem here (h : Suffix text (c : Cursor).byte src) (head : FirstLine src part rest) (top : Top part) :
    bodyEnd text c 0 = c := by
  have full : src ≠ [] := by
    rw [head.split]
    cases part
    · exact top.1.elim
    · simp
  have shown : topLevel (File.row text c part).slice := (topLevel_iff (head.split ▸ h)).mpr top
  rw [bodyEnd,seekBy,dif_pos (File.start_lt h full),File.cursor_row h head]
  simp [bodyStep,shown]

private theorem passed (h : Suffix text (c : Cursor).byte src) (full : src ≠ []) (head : FirstLine src part rest)
    (nested : ¬ (depth = 0 ∧ Top part)) :
    bodyEnd text c depth = bodyEnd text (File.row text c part).after (nesting (String.mk part).toSubstring depth) := by
  have skip : ¬ (depth == 0 && topLevel (File.row text c part).slice) := by
    intro mark
    obtain ⟨zero,top⟩ := Bool.and_eq_true_iff.mp mark
    exact nested ⟨beq_iff_eq.mp zero,(topLevel_iff (head.split ▸ h)).mp top⟩
  have spelling : nesting (File.row text c part).slice depth = nesting (String.mk part).toSubstring depth :=
    nested_window (head.split ▸ h)
  rw [bodyEnd,seekBy,dif_pos (File.start_lt h full),File.cursor_row h head]
  simp only [bodyStep,if_neg skip,spelling]
  rfl

theorem Span.seeks (span : Span depth src body tail pad) (h : Suffix text (c : Cursor).byte src) :
    bodyEnd text c depth = endpoint c body pad := by
  induction span generalizing c with
  | eof =>
    rw [bodyEnd,seekBy,dif_neg (Nat.not_lt.mpr (Nat.le_of_eq h.empty.symm))]
    rfl
  | here line top => exact Logical.here h line top
  | @last part depth full line nested =>
    have head : FirstLine part part [] := ⟨by simp,line,.inl rfl⟩
    rw [passed h full head nested,bodyEnd,seekBy,dif_neg]
    · simp [endpoint,File.row,Row.after,no_count line]
    · rw [h.size]
      change ¬ c.byte + width part + 1 < c.byte + width part
      omega
  | @more part depth rest body after pad line nested next ih =>
    have head : FirstLine (part ++ '\n' :: rest) part ('\n' :: rest) := ⟨rfl,line,.inr rfl⟩
    rw [passed h (by simp) head nested,ih h.advance.tail]
    have lf : '\n'.utf8Size = 1 := rfl
    simp [endpoint,lf,no_count line,File.row,Row.after,List.count_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end ViveProofs.CoreSyntax.Logical
