-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Tokens

/-! Source intervals are unique and ordered. At any byte reached during
    a word scan, the current quote and bracket mode decides whether the
    byte belongs to the word. -/

namespace ViveProofs.CoreSyntax

theorem Maximal.future (valid : stop ≤ s.utf8ByteSize) (extent : Maximal s stop i m j)
    (seen : Read s i m k n) (inside : k < stop) :
    k ≤ j ∧ (k < j ↔ ¬n.ends (byte s k)) := by
  have next := seen.wordEnd valid (Nat.le_of_lt inside)
  rw [extent.wordEnd valid] at next
  rw [next]
  by_cases boundary : n.ends (byte s k)
  · rw [wordEnd_step, if_pos inside, if_pos boundary]
    simp [boundary]
  · have more := wordEnd_progress valid inside boundary
    exact ⟨Nat.le_of_lt more, ⟨fun _ => boundary, fun _ => more⟩⟩

/-- A hash is included exactly while inside a quote, escaped or otherwise. -/
theorem Maximal.hash (valid : stop ≤ s.utf8ByteSize) (extent : Maximal s stop i m j)
    (seen : Read s i m k n) (inside : k < stop) (hash : byte s k = 35) :
    k < j ↔ n.quote ≠ .outside := by
  simpa [Mode.ends, hash] using (extent.future valid seen inside).2

/-- A space or parenthesis stays in the word exactly inside a quote or
    a type argument. The depth counts unmatched opening angle brackets. -/
theorem Maximal.separator (valid : stop ≤ s.utf8ByteSize) (extent : Maximal s stop i m j)
    (seen : Read s i m k n) (inside : k < stop)
    (separator : Space (byte s k) ∨ byte s k = 40 ∨ byte s k = 41) :
    k < j ↔ n.quote ≠ .outside ∨ n.depth ≠ 0 := by
  have other : byte s k ≠ 35 := by
    intro hash
    simp [hash, Space] at separator
  rw [(extent.future valid seen inside).2]
  simp [Mode.ends, other, separator]
  by_cases h : n.quote = .outside <;> simp [h]

theorem Tokens.bounds (h : Tokens s stop i ts) (member : t ∈ ts) :
    i ≤ t.first ∧ t.first < t.stop ∧ t.stop ≤ stop := by
  induction h with
  | eof | comment => cases member
  | gap _ _ _ ih =>
    obtain ⟨start,rest⟩ := ih member
    exact ⟨by omega, rest⟩
  | openParen _ _ _ ih | closeParen _ _ _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · simp [Token.first, Token.stop]
      omega
    · obtain ⟨start,rest⟩ := ih member
      exact ⟨by omega,rest⟩
  | word extent _ _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · have := extent.ordered
      simp [Token.first, Token.stop]
      omega
    · obtain ⟨start,rest⟩ := ih member
      exact ⟨by omega,rest⟩

theorem Tokens.separated (h : Tokens s stop i ts) :
    ts.Pairwise (fun x y => x.stop ≤ y.first) := by
  induction h with
  | eof | comment => exact .nil
  | gap _ _ _ ih => exact ih
  | openParen _ _ rest ih | closeParen _ _ rest ih | word _ _ rest ih =>
    exact .cons (fun _ mem => (rest.bounds mem).1) ih

private theorem first (extent : Maximal s stop i {} j) (more : i < j) :
    i < stop ∧ ¬ Space (byte s i) ∧ byte s i ≠ 35 ∧ byte s i ≠ 40 ∧ byte s i ≠ 41 := by
  have end_ := extent.ordered.2
  have accepts := extent.first more
  simp only [Mode.ends, true_and, not_or] at accepts
  exact ⟨by omega, accepts.2.1, accepts.1, accepts.2.2⟩

theorem Tokens.unique (valid : stop ≤ s.utf8ByteSize) (h : Tokens s stop i ts) (k : Tokens s stop i us) :
    ts = us := by
  have same {i j k} (a : Maximal s stop i {} j) (b : Maximal s stop i {} k) : j = k :=
    (a.wordEnd valid).symm.trans (b.wordEnd valid)
  induction h generalizing us with
  | word a more _ ih =>
    have start := first a more
    cases k with
    | word b _ rest =>
      cases same a b
      rw [ih rest]
    | _ => simp_all
  | eof | comment | gap | openParen | closeParen =>
    cases k with
    | word b positive _ =>
      have start := first b positive
      simp_all
    | _ => simp_all [Space] <;> apply_assumption <;> assumption

/-- Positions and the end of this line are uniquely determined by the
    original document, including omitted trivia and the comment suffix. -/
theorem physicalLine (s : String) (i : Nat) (valid : i ≤ s.utf8ByteSize) :
    let stop := Vive.Source.lineEnd s i
    ∃ ts, LineBoundary s i stop ∧ Tokens s stop i ts ∧
      Vive.Source.lineTokens ⟨s,⟨i⟩,⟨stop⟩⟩ = ts.map (Token.text s) ∧
      (∀ j us, LineBoundary s i j → Tokens s j i us → j = stop ∧ us = ts) := by
  obtain ⟨boundary,ts,lexed,text⟩ := (physicalLine_iff valid).mp ⟨rfl, rfl⟩
  refine ⟨ts, boundary, lexed, text.symm, ?_⟩
  intro j us other tokens
  have eq := other.unique boundary
  cases eq
  exact ⟨rfl, tokens.unique boundary.valid lexed⟩

end ViveProofs.CoreSyntax
