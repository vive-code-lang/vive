-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Bounds for the byte loops of the production lexer. In particular, a
    successful digit test at an underscore has a second byte to consume. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface.Lexer

theorem numeric_byte (seen : numericDigit (byteAt s i) hex) : i < s.utf8ByteSize := by
  by_cases h : i < s.utf8ByteSize
  · exact h
  · rw [byteAt, dif_neg h] at seen
    cases hex <;> contradiction

theorem numberEnd_bound (i : Offset start) (inside : i.val ≤ s.utf8ByteSize) :
    (numberEnd s hex i).val ≤ s.utf8ByteSize := by
  rw [numberEnd]
  split
  · dsimp only
    split
    · apply numberEnd_bound
      change i.val + 1 ≤ _
      omega
    split
    · rename_i combined
      have := numeric_byte (Bool.and_eq_true_iff.mp combined).2
      apply numberEnd_bound
      change i.val + 2 ≤ _
      omega
    · exact inside
  · exact inside
termination_by s.utf8ByteSize - i.val
decreasing_by all_goals simp only [Offset.add]; omega

theorem nameEnd_bound (i : Offset start) (inside : i.val ≤ s.utf8ByteSize) :
    (nameEnd s i).val ≤ s.utf8ByteSize := by
  rw [nameEnd]
  split
  · dsimp only
    split
    · apply nameEnd_bound
      change i.val + 1 ≤ _
      omega
    · exact inside
  · exact inside
termination_by s.utf8ByteSize - i.val
decreasing_by simp only [Offset.add]; omega

/-- A token starting with a name character or a digit consumes a nonempty
    span of actual input bytes, including at the end of the document. -/
theorem word_span {s : String} (inside : pos < s.utf8ByteSize)
    (alnum : letter (s.getUtf8Byte pos inside) ∨ digit (s.getUtf8Byte pos inside)) :
    let (stop, text) := word s mode pos (s.getUtf8Byte pos inside)
    pos < stop.val ∧ stop.val ≤ s.utf8ByteSize ∧ text = s.extract ⟨pos⟩ ⟨stop.val⟩ := by
  unfold word
  dsimp only
  split
  · exact ⟨(nameEnd s _).property, nameEnd_bound _ inside, rfl⟩
  split
  · refine ⟨(numberEnd s _ _).property, numberEnd_bound _ ?_, rfl⟩
    split
    · rename_i guard
      have ok := numeric_byte (hex := true) (Bool.and_eq_true_iff.mp guard).2
      simp only [Offset.first, Offset.add] at *
      omega
    · exact inside
  · rcases alnum with h | h <;> contradiction

end ViveProofs.Grammar.Lexer
