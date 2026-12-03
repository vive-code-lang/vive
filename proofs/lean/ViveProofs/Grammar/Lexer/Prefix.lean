-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Source

/-! The numeric reader selects its radix by testing a string prefix.
    Lean's substring comparison tests the corresponding scalar prefix. -/
namespace ViveProofs.Grammar.Lexer

private theorem eq_loop (h : Suffix s i (xs ++ tail)) (k : Suffix t j ys) (same : width xs = width ys) :
    String.substrEq.loop s t ⟨i⟩ ⟨j⟩ ⟨i + width xs⟩ ↔ xs = ys := by
  induction xs generalizing i j ys with
  | nil =>
    cases ys with
    | nil => rw [String.substrEq.loop.eq_1]; simp
    | cons y ys =>
      have := width_pos (xs := y :: ys) (by simp)
      rw [width_nil] at same
      omega
  | cons x xs ih =>
    have up := width_pos (xs := x :: xs) (by simp)
    cases ys with
    | nil => rw [width_nil] at same; omega
    | cons y ys =>
      simp only [List.cons_append] at h
      rw [String.substrEq.loop.eq_1, dif_pos (show i < i + width (x :: xs) by omega), h.char, k.char]
      simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, shift_pos]
      by_cases eq : x = y
      · subst y
        have sz : width xs = width ys := by simpa using same
        rw [width_cons, ←Nat.add_assoc, ih h.tail k.tail sz]
      · simp only [eq, false_and]

private theorem zero_add (p : String.Pos) : (0 : String.Pos) + p = p := by
  apply String.Pos.ext
  exact Nat.zero_add _

private theorem next (s : String) (i : Nat) :
    s.toSubstring.next ⟨i⟩ = if i = s.utf8ByteSize then ⟨i⟩ else s.next ⟨i⟩ := by
  unfold Substring.next String.toSubstring
  change (if (0 : String.Pos) + ⟨i⟩ = s.endPos then ⟨i⟩ else
    (⟨(s.next (0 + ⟨i⟩)).byteIdx - 0⟩ : String.Pos)) = _
  rw [zero_add]
  simp [String.endPos]

private theorem taken (h : Suffix s i cs) (n : Nat) :
    s.toSubstring.nextn n ⟨i⟩ = ⟨i + width (cs.take n)⟩ := by
  induction n generalizing i cs with
  | zero => simp [Substring.nextn]
  | succ n ih =>
    rw [Substring.nextn, next]
    cases cs with
    | nil => rw [if_pos h.empty, ih h]; simp
    | cons c cs =>
      rw [if_neg (Nat.ne_of_lt h.inside), String.next, h.char, shift_pos, ih h.tail]
      simp [Nat.add_assoc]

private theorem take (s : String) (n : Nat) :
    s.toSubstring.take n = {s.toSubstring with stopPos := ⟨width (s.toList.take n)⟩} := by
  unfold Substring.take
  change (⟨s, 0, 0 + s.toSubstring.nextn n ⟨0⟩⟩ : Substring) = _
  rw [taken (Suffix.start s), zero_add, Nat.zero_add]
  rfl

private theorem starts_take (s pre : String) :
    s.startsWith pre ↔ s.toList.take pre.length = pre.toList := by
  let xs := s.toList.take pre.length
  have h : Suffix s 0 (xs ++ s.toList.drop pre.length) := by
    simpa only [xs, List.take_append_drop] using Suffix.start s
  have fit : width xs ≤ s.utf8ByteSize := by rw [h.size, width_append]; omega
  rw [String.startsWith, take]
  change (decide (width xs = width pre.toList) &&
    (decide (0 + width xs ≤ s.utf8ByteSize) && decide (0 + width xs ≤ width pre.toList) &&
     String.substrEq.loop s pre ⟨0⟩ ⟨0⟩ ⟨0 + width xs⟩)) ↔ xs = pre.toList
  by_cases same : width xs = width pre.toList
  · have other : width xs ≤ width pre.toList := Nat.le_of_eq same
    have := eq_loop h (Suffix.start pre) same
    simp only [Nat.zero_add] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add, this]
    exact ⟨fun a => a.2.2, fun a => ⟨same, ⟨fit, other⟩, a⟩⟩
  · have ne : xs ≠ pre.toList := fun e => same (congrArg width e)
    simp only [Bool.and_eq_true, decide_eq_true_eq, same, ne, false_and]

theorem startsWith_iff (s pre : String) : s.startsWith pre ↔ ∃ rest, s.toList = pre.toList ++ rest := by
  rw [starts_take]
  constructor
  · intro hit
    exact ⟨s.toList.drop pre.length, by rw [←hit, List.take_append_drop]⟩
  · rintro ⟨rest, h⟩
    rw [h]
    exact List.take_left

end ViveProofs.Grammar.Lexer
