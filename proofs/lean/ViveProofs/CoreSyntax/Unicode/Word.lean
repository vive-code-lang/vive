-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Unicode.Scalar
import ViveProofs.CoreSyntax.WordScan

/-! The maximal word as a sequence of source characters. Its UTF-8
    width determines the exact position returned by the byte scanner. -/

namespace ViveProofs.CoreSyntax
open ViveProofs.Text

theorem Read.trans (a : Read s i m j n) (b : Read s j n k q) : Read s i m k q := by
  induction a with
  | here => exact b
  | step fit ok _ ih => exact .step fit ok (ih b)

theorem Maximal.extend (head : Read s i m j n) (tail : Maximal s stop j n k) :
    Maximal s stop i m k := by
  obtain ⟨q,read,last⟩ := tail
  exact ⟨q, head.trans read, last⟩

namespace Unicode

/-- The word scanned in mode m, and the remaining unconsumed characters. -/
inductive Word : Mode → List Char → List Char → List Char → Prop where
  | eof : Word m [] [] []
  | stop (sep : Ends m c) : Word m (c :: cs) [] (c :: cs)
  | char (data : ¬Ends m c) (rest : Word (advance m c) cs taken after) :
      Word m (c :: cs) (c :: taken) after

/-- A plain prefix ends before the first unquoted space. -/
theorem Word.stops (pre : List Char) (plain : ∀ c ∈ pre, advance {} c = {})
    (w : Word {} source (pre ++ ' ' :: rest) tail) : False := by
  induction pre generalizing source with
  | nil =>
    cases w with | char data _ => exact data (by decide)
  | cons c cs ih =>
    cases w with
    | char _ tail =>
      rw [plain c (.head _)] at tail
      exact ih (List.forall_mem_cons.mp plain).2 tail

theorem Word.exists (source : List Char) (m : Mode) : ∃ word rest, Word m source word rest := by
  induction source generalizing m with
  | nil => exact ⟨_,_,.eof⟩
  | cons c cs ih =>
    by_cases h : Ends m c
    · exact ⟨_,_,.stop h⟩
    · obtain ⟨_,_,tail⟩ := ih (advance m c)
      exact ⟨_,_,.char h tail⟩

theorem Word.split (w : Word m source taken rest) : source = taken ++ rest := by
  induction w with
  | eof | stop => rfl
  | char _ _ ih => simp [ih]

theorem Word.atBoundary (w : Word m source taken rest) (at_ : Suffix s i (source ++ after)) :
    Maximal s (i + width source) i m (i + width taken) := by
  induction w generalizing i with
  | eof => exact ⟨_, .here, .inl rfl⟩
  | @stop m c cs sep =>
    have pos := c.utf8Size_pos
    exact ⟨m, .here, .inr ⟨by simp [width_cons]; omega, (ends_iff at_).mpr sep⟩⟩
  | @char m c cs take rem data _ ih =>
    simp only [width_cons, ← Nat.add_assoc]
    exact Maximal.extend (consume_scalar at_ data) (ih at_.tail)

theorem Word.spelling (w : Word m source taken rest) (at_ : Suffix s i (source ++ after)) :
    s.extract ⟨i⟩ ⟨i + width taken⟩ = String.mk taken := by
  rw [w.split, List.append_assoc] at at_
  exact at_.extract

theorem Word.resume (w : Word m source taken rest) (at_ : Suffix s i (source ++ after)) :
    Suffix s (i + width taken) (rest ++ after) := by
  rw [w.split, List.append_assoc] at at_
  exact at_.advance

/-- The caller supplies a scalar-aligned window. Reading a word stays
    aligned and recovers the exact authored characters, including delimiters
    inside quotes and angle brackets. -/
theorem wordEnd_scalars (at_ : Suffix s i (source ++ after)) (m : Mode)
    (valid : i + width source ≤ s.utf8ByteSize) :
    let j := wordEnd s (i + width source) valid i m
    ∃ word rest, Word m source word rest ∧ j = i + width word ∧
      s.extract ⟨i⟩ ⟨j⟩ = String.mk word ∧ Suffix s j (rest ++ after) := by
  obtain ⟨word,rest,h⟩ := Word.exists source m
  dsimp only
  rw [(h.atBoundary at_).wordEnd valid]
  exact ⟨word,rest,h,rfl,h.spelling at_,h.resume at_⟩

end Unicode
end ViveProofs.CoreSyntax
