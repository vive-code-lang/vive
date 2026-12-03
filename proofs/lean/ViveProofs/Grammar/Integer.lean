-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.IntegerBytes

/-! S-LEX-001. An integer token is a nonempty sequence of ASCII digits,
    with at most one underscore between successive digits. A lowercase
    `0x` prefix selects hexadecimal. The value accumulates in `Nat`;
    checking its destination domain belongs to elaboration. -/

namespace ViveProofs.Grammar.Lexical

open Vive.Surface
open number (readDigits)

/-- The UTF-8 byte at `i` spells digit `d` in the selected radix. -/
def DigitAt (raw : String) (hex : Bool) (i d : Nat) : Prop :=
  ∃ h : i < raw.utf8ByteSize, digitValue hex (raw.getUtf8Byte i h) = some d

def SeparatorAt (raw : String) (i : Nat) : Prop :=
  ∃ h : i < raw.utf8ByteSize, (raw.getUtf8Byte i h).toNat = 95

/-- Read a whole digit sequence beginning at byte `i`. Each production
    consumes a digit. The only way to consume an underscore is between
    two applications of the digit rule. -/
inductive Digits (raw : String) (hex : Bool) : Nat → Nat → Nat → Prop where
  | last (digit : DigitAt raw hex i d) (ends : i + 1 = raw.utf8ByteSize) :
      Digits raw hex i n (n * radix hex + d)
  | more (digit : DigitAt raw hex i d) (rest : Digits raw hex (i + 1) (n * radix hex + d) value) :
      Digits raw hex i n value
  | separated (digit : DigitAt raw hex i d) (sep : SeparatorAt raw (i + 1))
      (rest : Digits raw hex (i + 2) (n * radix hex + d) value) :
      Digits raw hex i n value

def Integer (raw : String) (value : Nat) : Prop :=
  if raw.startsWith "0x" then Digits raw true 2 0 value else Digits raw false 0 0 value

private theorem digit_iff (raw : String) (hex : Bool) (i n v : Nat) :
    readDigits raw hex i n true = some v ↔
      ∃ d, DigitAt raw hex i d ∧ readDigits raw hex (i + 1) (n * radix hex + d) false = some v := by
  rw [readDigits_eq]
  by_cases h : i < raw.utf8ByteSize
  · cases eq : digitValue hex (raw.getUtf8Byte i h) <;> simp [DigitAt, h, eq]
  · simp [DigitAt, h]

private theorem tail_iff (i n v : Nat) (valid : i ≤ raw.utf8ByteSize) :
    readDigits raw hex i n false = some v ↔
      (i = raw.utf8ByteSize ∧ n = v) ∨ readDigits raw hex i n true = some v ∨
      (SeparatorAt raw i ∧ readDigits raw hex (i + 1) n true = some v) := by
  rw [readDigits_eq raw hex i n false, readDigits_eq raw hex i n true]
  by_cases h : i < raw.utf8ByteSize
  · have ne : i ≠ raw.utf8ByteSize := by omega
    by_cases sep : (raw.getUtf8Byte i h).toNat = 95
    · simp [h, ne, sep, SeparatorAt, digitValue_separator hex _ sep]
    · simp [h, ne, sep, SeparatorAt]
  · have eq : i = raw.utf8ByteSize := by omega
    simp [eq, SeparatorAt]

private theorem Digits.read (d : Digits raw hex i n v) : readDigits raw hex i n true = some v := by
  induction d with
  | last here ends =>
    refine (digit_iff ..).mpr ⟨_, here, (tail_iff _ _ _ (Nat.le_of_eq ends)).mpr (.inl ⟨ends, rfl⟩)⟩
  | more here _ ih =>
    refine (digit_iff ..).mpr ⟨_, here, ?_⟩
    obtain ⟨bound, _⟩ := here
    exact (tail_iff _ _ _ bound).mpr (.inr (.inl ih))
  | separated here sep _ ih =>
    refine (digit_iff ..).mpr ⟨_, here, ?_⟩
    obtain ⟨bound, _⟩ := here
    exact (tail_iff _ _ _ bound).mpr (.inr (.inr ⟨sep, ih⟩))

private theorem digits_of_read (got : readDigits raw hex i n true = some v) : Digits raw hex i n v := by
  obtain ⟨d, here, tail⟩ := (digit_iff ..).mp got
  have ⟨bound, _⟩ := here
  rcases (tail_iff _ _ _ bound).mp tail with ⟨eq, rfl⟩ | next | ⟨sep, next⟩
  · exact .last here eq
  · exact .more here (digits_of_read next)
  · exact .separated here sep (digits_of_read next)
termination_by raw.utf8ByteSize - i

private def parse (raw : String) :=
  let hex := raw.startsWith "0x"
  readDigits raw hex (if hex then 2 else 0) 0 true

private theorem parse_iff (raw : String) (v : Nat) : parse raw = some v ↔ Integer raw v := by
  unfold parse Integer
  cases raw.startsWith "0x" <;> exact ⟨digits_of_read, Digits.read⟩

def integer (raw : String) : Bool := (parse raw).isSome

theorem integer_iff (raw : String) : integer raw = true ↔ ∃ n, Integer raw n := by
  simp [integer, Option.isSome_iff_exists, parse_iff]

/-- Exact specification of the production numeric-token reader. It reads
    the token it was given and preserves the parser cursor on success. -/
theorem number_iff (t : Token) (cursor after : Cursor) (n : Nat) :
    Pass.finish (number t) cursor = .ok (n, after) ↔ Integer t.text n ∧ cursor = after := by
  rw [← parse_iff]
  unfold number
  change Pass.finish (match parse t.text with
    | some v => pure v
    | _ => syntaxError t "invalid numeric literal") cursor = _ ↔ _
  cases parse t.text with
  | none =>
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      cases h
  | some v =>
    change Except.ok (v, cursor) = Except.ok (n, after) ↔ _
    simp

end ViveProofs.Grammar.Lexical
