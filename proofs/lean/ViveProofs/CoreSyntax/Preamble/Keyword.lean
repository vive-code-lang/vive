-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Preamble.Gap
import ViveProofs.Text.StripPrefix

/-! A preamble keyword occupies its whole identifier. Trivia can
    follow it immediately, as can punctuation. The module name
    extends through letters, digits, underscores and periods. -/
namespace ViveProofs.CoreSyntax.Preamble
open Text (Suffix width window)
open Vive.Surface.Preamble (tail identifier qualified keyword following skip)

theorem identifier_iff (c : Char) : identifier c ↔
    ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c = '_' := by
  simp [identifier,Char.isAlphanum,Char.isAlpha,Char.isUpper,Char.isLower,Char.isDigit,or_assoc]
  rfl

theorem tail_eq (h : Suffix s i src) : tail s i = window s i src := by
  unfold tail window
  rw [String.endPos,h.size]

theorem take (h : Suffix s i src) (p : Char → Bool) :
    (tail s i).takeWhile p = window s i (src.takeWhile p) := by
  have pos : Suffix s i (src ++ []) := by simpa using h
  rw [tail_eq h]
  unfold window Substring.takeWhile
  dsimp only
  rw [pos.takeWhile_pos]

def Word (word : String) (src rest : List Char) :=
  src = word.toList ++ rest ∧ ¬rest.head?.any identifier

private theorem guard_iff (h : Suffix s i src) :
    (!(window s i src).isEmpty && identifier (window s i src).front) = src.head?.any identifier := by
  cases src with
  | nil =>
    have empty : (window s i []).isEmpty := Text.window_empty.mpr rfl
    simp [empty]
  | cons c cs =>
    have pos : Suffix s i ((c::cs) ++ []) := by simpa using h
    have full : (window s i (c::cs)).isEmpty = false := Bool.eq_false_iff.mpr (by simp)
    simp [full,pos.front_window]

theorem keyword_spec (h : Suffix s i src) (word : String) : Shift s (keyword s i word) (Word word src) := by
  have pos : Suffix s i (src ++ []) := by simpa using h
  let n := i + width word.toList
  have next {rest} (e : src = word.toList ++ rest) : Suffix s n rest := by rw [e] at h; exact h.advance
  unfold keyword
  rw [tail_eq h]
  constructor
  · intro j hit
    cases found : (window s i src).dropPrefix? word.toSubstring with
    | none => rw [found] at hit; cases hit
    | some r =>
      obtain ⟨rest,e,rfl⟩ := (pos.dropPrefix_window _).mp found
      rw [found] at hit
      change (if _ then none else some n) = some j at hit
      rw [guard_iff (next e)] at hit
      split at hit
      · cases hit
      · cases hit; exact ⟨rest,⟨e,by assumption⟩,next e⟩
  · rintro rest ⟨e,last⟩
    refine ⟨n,?_,next e⟩
    rw [(pos.dropPrefix_window _).mpr ⟨rest,e,rfl⟩]
    change (if _ then none else some n) = some n
    rw [guard_iff (next e),if_neg last]

def Follow (word : String) (src rest : List Char) := ∃ tail, Word word src tail ∧ Gap tail rest

theorem following_spec (h : Suffix s i src) (word : String) : Shift s (following s i word) (Follow word src) :=
  (keyword_spec h word).chain (skip s) (fun _ _ pos => skip_spec pos)

end ViveProofs.CoreSyntax.Preamble
