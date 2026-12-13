-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Bounds for the byte loops of the production lexer. In particular, a
    successful digit test at an underscore has a second byte to consume. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface.Lexer

def marker : RadixPrefix → Char
  | .hex => 'x'
  | .binary => 'b'

theorem prefix_iff (p : RadixPrefix) :
    prefix? s i b = some p ↔ b = ascii '0' ∧ byteAt s (i+1) = ascii (marker p) ∧
      numericDigit (byteAt s (i+2)) (some p) := by
  unfold prefix? radixAt?
  have distinct : ascii 'x' ≠ ascii 'b' := by decide
  by_cases zero : b = ascii '0' <;> by_cases hex : byteAt s (i+1) = ascii 'x' <;>
    by_cases bin : byteAt s (i+1) = ascii 'b' <;>
    cases p <;> simp [marker,zero,hex,bin,distinct,Ne.symm distinct,Bool.and_eq_true,beq_iff_eq]

theorem numeric_byte (seen : numericDigit (byteAt s i) pre) : i < s.utf8ByteSize := by
  by_cases h : i < s.utf8ByteSize
  · exact h
  · rw [byteAt, dif_neg h] at seen
    rcases pre with _ | (_ | _) <;> contradiction

theorem numberEnd_bound (i : Offset start) (inside : i.val ≤ s.utf8ByteSize) :
    (numberEnd s pre i).val ≤ s.utf8ByteSize := by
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

/-- The two checkpoints below expose the private decimal extension in
    `word` by definitional reduction. Both use production `numberEnd`. -/
def withFraction (s : String) (i : Offset pos) (k : Offset pos → Offset pos) : Offset pos :=
  if byteAt s i.val == ascii '.' && digit (byteAt s (i.val+1)) then k (numberEnd s none (i.add 2)) else k i

def fractionEnd (s : String) (i : Offset pos) : Offset pos := withFraction s i id

/-- An exponent marker and optional sign require an initial decimal digit. -/
def exponentEnd (s : String) (stop : Offset pos) : Offset pos :=
  let mark := byteAt s stop.val
  if mark == ascii 'e' || mark == ascii 'E' then
    let sign := byteAt s (stop.val+1)
    let first := stop.add (if sign == ascii '-' || sign == ascii '+' then 2 else 1)
    if digit (byteAt s first.val) then numberEnd s none (first.add 1) else stop
  else stop

def decimalEnd (s : String) (i : Offset pos) : Offset pos := withFraction s i (exponentEnd s)

theorem decimalEnd_eq : decimalEnd s i = exponentEnd s (fractionEnd s i) := by
  unfold decimalEnd fractionEnd withFraction
  split <;> rfl

theorem decimalEnd_bound (i : Offset start) (inside : i.val ≤ s.utf8ByteSize) :
    (decimalEnd s i).val ≤ s.utf8ByteSize := by
  have fraction : (fractionEnd s i).val ≤ s.utf8ByteSize := by
    unfold fractionEnd withFraction
    split
    · rename_i h
      have ok := numeric_byte (pre := none) (Bool.and_eq_true_iff.mp h).2
      exact numberEnd_bound _ (show i.val + 2 ≤ _ by omega)
    · exact inside
  rw [decimalEnd_eq]
  unfold exponentEnd
  dsimp only
  split
  · generalize (fractionEnd s i).add _ = first
    split
    · rename_i h
      exact numberEnd_bound _ (numeric_byte (pre := none) h)
    · exact fraction
  · exact fraction

/-- A token starting with a name character or a digit consumes a nonempty
    span of actual input bytes, including at the end of the document. -/
theorem word_span {s : String} (inside : pos < s.utf8ByteSize)
    (alnum : letter (s.getUtf8Byte pos inside) ∨ digit (s.getUtf8Byte pos inside)) :
    let (stop, text) := word s pos (s.getUtf8Byte pos inside)
    pos < stop.val ∧ stop.val ≤ s.utf8ByteSize ∧ text = s.extract ⟨pos⟩ ⟨stop.val⟩ := by
  unfold word
  dsimp only
  split
  · exact ⟨(nameEnd s _).property, nameEnd_bound _ inside, rfl⟩
  split
  · let pre := prefix? s pos (s.getUtf8Byte pos inside)
    let next := if pre.isSome then (Offset.first pos).add 1 else Offset.first pos
    let n := numberEnd s pre next
    have bounded : n.val ≤ s.utf8ByteSize := by
      apply numberEnd_bound
      unfold next
      split
      · rename_i flag
        obtain ⟨p, hit⟩ := Option.isSome_iff_exists.mp flag
        have := numeric_byte ((prefix_iff p).mp hit).2.2
        change pos+2 ≤ _
        omega
      · exact inside
    let end_ := if pre.isSome then n else decimalEnd s n
    have valid : end_.val ≤ s.utf8ByteSize := by unfold end_; split <;> first | exact decimalEnd_bound _ bounded | exact bounded
    exact ⟨end_.property,valid,rfl⟩
  · rcases alnum with h | h <;> contradiction

end ViveProofs.Grammar.Lexer
