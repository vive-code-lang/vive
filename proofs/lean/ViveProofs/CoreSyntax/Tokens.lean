-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.WordScan

/-! C-LEX-001. All and only the tokens described by the lexical grammar
    are emitted by the production scanner. The proof returns source spans
    without adding position records to the compiler. -/

namespace ViveProofs.CoreSyntax
open Vive.Source Vive.Source.LineLexer

private theorem words_step (s : String) (stop : Nat) (valid : stop ≤ s.utf8ByteSize) (i : Nat)
    (acc : List String) :
    scan.words s stop valid i acc =
      if i < stop then
        if Space (byte s i) then scan.words s stop valid (i+1) acc
        else if byte s i = 35 then acc.reverse
        else if byte s i = 40 then scan.words s stop valid (i+1) ("(" :: acc)
        else if byte s i = 41 then scan.words s stop valid (i+1) (")" :: acc)
        else let j := wordEnd s stop valid i {}
             scan.words s stop valid j (s.extract ⟨i⟩ ⟨j⟩ :: acc)
      else acc.reverse := by
  rw [scan.words.eq_def]
  by_cases inside : i < stop
  · rw [dif_pos inside, if_pos inside, scanByte_eq]
    simp only [whitespace_iff, show ascii '(' = 40 from rfl, show ascii ')' = 41 from rfl,
      show ascii '#' = 35 from rfl, Bool.or_eq_true, beq_iff_eq]
    by_cases space : Space (byte s i)
    · simp [space]
    by_cases hash : byte s i = 35
    · simp [hash, Space]
    by_cases left : byte s i = 40
    · simp [left, Space]
    by_cases right : byte s i = 41
    · simp [right, Space]
    have w := wordEnd_first valid inside (by simp [Mode.ends, space, hash, left, right])
    simp only [beq_iff_eq] at w
    simp [space, hash, left, right, w]
  · rw [dif_neg inside, if_neg inside]

theorem Maximal.first (h : Maximal s stop i m j) (more : i < j) :
    ¬m.ends (byte s i) := by
  obtain ⟨_,read,_⟩ := h
  cases read with
  | here => omega
  | step _ ok _ => exact ok

private theorem Tokens.read (valid : stop ≤ s.utf8ByteSize) (h : Tokens s stop i ts)
    (acc : List String) :
    scan.words s stop valid i acc = acc.reverse ++ ts.map (Token.text s) := by
  induction h generalizing acc with
  | eof =>
    rw [words_step]
    simp
  | comment inside hash =>
    rw [words_step]
    simp [inside, hash, Space]
  | gap inside space tail ih =>
    rw [words_step, if_pos inside, if_pos space, ih]
  | openParen inside left tail ih | closeParen inside left tail ih =>
    rw [words_step]
    simp [inside, left, Space, ih, Token.text]
  | word extent positive tail ih =>
    have bounds := extent.ordered
    have first := extent.first positive
    simp only [Mode.ends, true_and, not_or] at first
    rw [words_step, if_pos (by omega), if_neg first.2.1, if_neg first.1, if_neg first.2.2.1,
      if_neg first.2.2.2, extent.wordEnd valid]
    simp [ih, Token.text]

theorem Tokens.exists (s : String) (stop : Nat) (valid : stop ≤ s.utf8ByteSize)
    (i : Nat) (start : i ≤ stop) : ∃ ts, Tokens s stop i ts := by
  by_cases inside : i < stop
  · by_cases hash : byte s i = 35
    · exact ⟨[],.comment inside hash⟩
    by_cases delim : Mode.ends {} (byte s i)
    · obtain ⟨ts,tail⟩ := Tokens.exists s stop valid (i+1) inside
      rcases delim.2 with impossible | ⟨_, space | left | right⟩
      · contradiction
      · exact ⟨ts, .gap inside space tail⟩
      · exact ⟨_, .openParen inside left tail⟩
      · exact ⟨_, .closeParen inside right tail⟩
    · have extent := wordEnd_maximal s stop valid i start {}
      have positive := wordEnd_progress valid inside delim
      obtain ⟨ts,tail⟩ := Tokens.exists s stop valid _ extent.ordered.2
      exact ⟨_, .word extent positive tail⟩
  · have end_ : i = stop := by omega
    exact ⟨[], end_ ▸ .eof⟩
termination_by stop - i

theorem scan_iff (valid : stop ≤ s.utf8ByteSize) (start : i ≤ stop) :
    scan s i stop valid = words ↔ ∃ ts, Tokens s stop i ts ∧ ts.map (Token.text s) = words := by
  have read {ts} (h : Tokens s stop i ts) : scan s i stop valid = ts.map (Token.text s) :=
    h.read valid []
  constructor
  · intro out
    obtain ⟨ts,h⟩ := Tokens.exists s stop valid i start
    exact ⟨ts, h, (read h).symm.trans out⟩
  · rintro ⟨ts,h,rfl⟩
    exact read h

theorem lineTokens_iff (line : Substring) (ordered : line.startPos.byteIdx ≤ line.stopPos.byteIdx)
    (valid : line.stopPos.byteIdx ≤ line.str.utf8ByteSize) :
    lineTokens line = words ↔ ∃ ts, Tokens line.str line.stopPos.byteIdx line.startPos.byteIdx ts ∧
      ts.map (Token.text line.str) = words := by
  simp only [lineTokens, Nat.min_eq_left valid, scan_iff valid ordered]

theorem tokens_iff (s : String) :
    tokens s = words ↔ ∃ ts, Tokens s s.utf8ByteSize 0 ts ∧ ts.map (Token.text s) = words :=
  lineTokens_iff s.toSubstring (Nat.zero_le _) (Nat.le_refl _)

/-- The physical line used by the module reader has the specified
    terminator and exactly the specified tokens. Offsets are file-relative. -/
theorem physicalLine_iff (firstValid : first ≤ s.utf8ByteSize) :
    (lineEnd s first = stop ∧ lineTokens ⟨s,⟨first⟩,⟨stop⟩⟩ = words) ↔
      LineBoundary s first stop ∧ ∃ ts, Tokens s stop first ts ∧ ts.map (Token.text s) = words := by
  rw [lineEnd_iff firstValid]
  by_cases boundary : LineBoundary s first stop
  · simp only [boundary, true_and]
    exact lineTokens_iff _ boundary.ordered boundary.valid
  · simp [boundary]

end ViveProofs.CoreSyntax
