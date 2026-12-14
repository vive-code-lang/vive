-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import ViveProofs.CoreSyntax.Lexicon

/-! The maximal word rule decides the production reader's byte limit. -/

namespace ViveProofs.CoreSyntax
open Vive.Source.LineLexer

theorem scanByte_eq (s : String) (i stop : Nat) (valid : stop ≤ s.utf8ByteSize) (inside : i < stop) :
    scan.byte s stop valid i inside = byte s i :=
  (byte_at _ _ (Nat.lt_of_lt_of_le inside valid)).symm

theorem whitespace_iff (b : UInt8) : whitespace b = true ↔ Space b := by
  change ((b == 32 || b == 9 || b == 13 || b == 10) = true) ↔ _
  simp [Space, or_assoc]

private def flags : Quote → Bool × Bool
  | .outside => (false,false)
  | .quoted => (true,false)
  | .escaped => (true,true)

def wordEnd (s : String) (stop : Nat) (valid : stop ≤ s.utf8ByteSize) (i : Nat) (m : Mode) :=
  scan.tokenEnd s stop valid i m.depth (flags m.quote).1 (flags m.quote).2 m.dimensions

theorem wordEnd_step (s : String) (stop : Nat) (valid : stop ≤ s.utf8ByteSize) (i : Nat) (m : Mode) :
    wordEnd s stop valid i m =
      if i < stop then
        if m.ends (byte s i) then i else wordEnd s stop valid (i+1) (m.consume (byte s i))
      else i := by
  unfold wordEnd
  rw [scan.tokenEnd.eq_1]
  by_cases inside : i < stop
  · rw [dif_pos inside, if_pos inside, scanByte_eq]
    simp only [show ascii '"' = 34 from rfl, show ascii '\\' = 92 from rfl,
      show ascii '#' = 35 from rfl, show ascii '(' = 40 from rfl, show ascii ')' = 41 from rfl,
      show ascii '<' = 60 from rfl, show ascii '>' = 62 from rfl, show ascii ':' = 58 from rfl,
      show ascii '[' = 91 from rfl, show ascii ']' = 93 from rfl]
    rcases m with ⟨depth,quote,dims⟩
    cases quote with
    | outside =>
      by_cases quoted : byte s i = 34
      · simp [quoted, flags, Mode.ends, Mode.consume, Space]
      · by_cases colon : byte s i = 58
        · simp [colon, flags, Mode.ends, Mode.consume, whitespace_iff, Space]
        · simp [flags, Mode.ends, Mode.consume, quoted, colon, beq_eq_false_iff_ne.mpr colon, whitespace_iff, or_assoc]
          split <;> try rfl
          split <;> try rfl
          split <;> rfl
    | quoted =>
      by_cases q : byte s i = 34
      · simp [q, flags, Mode.ends, Mode.consume]
      · by_cases esc : byte s i = 92
        · simp [esc, flags, Mode.ends, Mode.consume]
        · simp [q, esc, beq_eq_false_iff_ne.mpr q, beq_eq_false_iff_ne.mpr esc, bne, flags, Mode.ends, Mode.consume]
    | escaped => simp [flags, Mode.ends, Mode.consume]
  · rw [dif_neg inside, if_neg inside]

theorem wordEnd_maximal (s : String) (stop : Nat) (valid : stop ≤ s.utf8ByteSize)
    (i : Nat) (start : i ≤ stop) (m : Mode) :
    Maximal s stop i m (wordEnd s stop valid i m) := by
  rw [wordEnd_step]
  by_cases inside : i < stop
  · rw [if_pos inside]
    by_cases end_ : m.ends (byte s i)
    · rw [if_pos end_]
      exact ⟨m, .here, .inr ⟨inside, end_⟩⟩
    · rw [if_neg end_]
      obtain ⟨n, read, last⟩ := wordEnd_maximal s stop valid (i+1) (by omega) (m.consume (byte s i))
      exact ⟨n, .step (by omega) end_ read, last⟩
  · rw [if_neg inside]
    exact ⟨m, .here, .inl (by omega)⟩
termination_by stop - i

theorem Read.wordEnd (valid : stop ≤ s.utf8ByteSize) (h : Read s i m j n) (fits : j ≤ stop) :
    wordEnd s stop valid i m = wordEnd s stop valid j n := by
  induction h with
  | here => rfl
  | step _ accepts rest ih =>
    have bound := rest.ordered
    rw [wordEnd_step, if_pos (by omega), if_neg accepts]
    exact ih fits

theorem Maximal.wordEnd (valid : stop ≤ s.utf8ByteSize) (h : Maximal s stop i m j) :
    wordEnd s stop valid i m = j := by
  have fits := h.ordered.2
  obtain ⟨_, read, last⟩ := h
  rw [read.wordEnd valid fits, wordEnd_step]
  rcases last with rfl | ⟨inside, end_⟩
  · simp
  · rw [if_pos inside, if_pos end_]

theorem wordEnd_iff (valid : stop ≤ s.utf8ByteSize) (start : i ≤ stop) :
    wordEnd s stop valid i m = j ↔ Maximal s stop i m j :=
  ⟨fun h => h ▸ wordEnd_maximal s stop valid i start m, fun h => h.wordEnd valid⟩

theorem wordEnd_progress (valid : stop ≤ s.utf8ByteSize) (inside : i < stop)
    (take_ : ¬m.ends (byte s i)) : i < wordEnd s stop valid i m := by
  rw [wordEnd_step, if_pos inside, if_neg take_]
  exact (wordEnd_maximal s stop valid (i+1) inside (m.consume (byte s i))).ordered.1

/-- The reader consumes the initial byte before its tail scan. -/
theorem wordEnd_first (valid : stop ≤ s.utf8ByteSize) (inside : i < stop)
    (take_ : ¬Mode.ends {} (byte s i)) :
    max (i+1) (scan.tokenEnd s stop valid (i+1)
      (if byte s i == ascii '<' then 1 else 0) (byte s i == ascii '"') false (byte s i == ascii ':')) =
      wordEnd s stop valid i {} := by
  have next := wordEnd_step s stop valid i {}
  rw [if_pos inside, if_neg take_] at next
  have tail : scan.tokenEnd s stop valid (i+1)
      (if byte s i == ascii '<' then 1 else 0) (byte s i == ascii '"') false (byte s i == ascii ':') =
      wordEnd s stop valid i {} := by
    rw [next]
    simp only [wordEnd, Mode.consume, show ascii '<' = 60 from rfl, show ascii '"' = 34 from rfl,show ascii ':' = 58 from rfl]
    by_cases q : byte s i = 34
    · simp [q, flags]
    · by_cases a : byte s i = 60
      · simp [a, flags]
      · by_cases colon : byte s i = 58
        · simp [colon, flags]
        · by_cases z : byte s i = 62 <;>
            simp [q, a, z, colon, beq_eq_false_iff_ne.mpr q, beq_eq_false_iff_ne.mpr colon, flags]
  rw [tail, Nat.max_eq_right (wordEnd_progress valid inside take_)]

end ViveProofs.CoreSyntax
