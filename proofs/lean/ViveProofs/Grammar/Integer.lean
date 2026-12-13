-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.IntegerBytes
import ViveProofs.Text.Natural
import ViveProofs.Grammar.Lexer.Ascii

/-! S-LEX-001. An integer token is a nonempty sequence of ASCII digits,
    with at most one underscore between successive digits. A lowercase
    `0x` or `0b` prefix selects hexadecimal or binary. The value accumulates in `Nat`;
    checking its destination domain belongs to elaboration. -/

namespace ViveProofs.Grammar.Lexical

open Vive.Surface
open number (readDigits)
open Vive.Surface.Lexer (RadixPrefix)

/-- The UTF-8 byte at `i` spells digit `d` in the selected radix. -/
def DigitAt (raw : String) (pre : Option RadixPrefix) (i d : Nat) : Prop :=
  ∃ h : i < raw.utf8ByteSize, digitValue pre (raw.getUtf8Byte i h) = some d

def SeparatorAt (raw : String) (i : Nat) : Prop :=
  ∃ h : i < raw.utf8ByteSize, (raw.getUtf8Byte i h).toNat = 95

/-- Read a whole digit sequence beginning at byte `i`. Each production
    consumes a digit. The only way to consume an underscore is between
    two applications of the digit rule. -/
inductive Digits (raw : String) (pre : Option RadixPrefix) : Nat → Nat → Nat → Prop where
  | last (digit : DigitAt raw pre i d) (ends : i + 1 = raw.utf8ByteSize) :
      Digits raw pre i n (n * radix pre + d)
  | more (digit : DigitAt raw pre i d) (rest : Digits raw pre (i + 1) (n * radix pre + d) value) :
      Digits raw pre i n value
  | separated (digit : DigitAt raw pre i d) (sep : SeparatorAt raw (i + 1))
      (rest : Digits raw pre (i + 2) (n * radix pre + d) value) :
      Digits raw pre i n value

def Integer (raw : String) (value : Nat) : Prop :=
  if raw.startsWith "0x" then Digits raw (some .hex) 2 0 value
  else if raw.startsWith "0b" then Digits raw (some .binary) 2 0 value
  else Digits raw none 0 0 value

private theorem digit_iff (raw : String) (pre : Option RadixPrefix) (i n v : Nat) :
    readDigits raw pre i n true = some v ↔
      ∃ d, DigitAt raw pre i d ∧ readDigits raw pre (i + 1) (n * radix pre + d) false = some v := by
  rw [readDigits_eq]
  by_cases h : i < raw.utf8ByteSize
  · cases eq : digitValue pre (raw.getUtf8Byte i h) <;> simp [DigitAt, h, eq]
  · simp [DigitAt, h]

private theorem tail_iff (i n v : Nat) (valid : i ≤ raw.utf8ByteSize) :
    readDigits raw pre i n false = some v ↔
      (i = raw.utf8ByteSize ∧ n = v) ∨ readDigits raw pre i n true = some v ∨
      (SeparatorAt raw i ∧ readDigits raw pre (i + 1) n true = some v) := by
  rw [readDigits_eq raw pre i n false, readDigits_eq raw pre i n true]
  by_cases h : i < raw.utf8ByteSize
  · have ne : i ≠ raw.utf8ByteSize := by omega
    by_cases sep : (raw.getUtf8Byte i h).toNat = 95
    · simp [h, ne, sep, SeparatorAt, digitValue_separator pre _ sep]
    · simp [h, ne, sep, SeparatorAt]
  · have eq : i = raw.utf8ByteSize := by omega
    simp [eq, SeparatorAt]

private theorem Digits.read (d : Digits raw pre i n v) : readDigits raw pre i n true = some v := by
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

private theorem digits_of_read (got : readDigits raw pre i n true = some v) : Digits raw pre i n v := by
  obtain ⟨d, here, tail⟩ := (digit_iff ..).mp got
  have ⟨bound, _⟩ := here
  rcases (tail_iff _ _ _ bound).mp tail with ⟨eq, rfl⟩ | next | ⟨sep, next⟩
  · exact .last here eq
  · exact .more here (digits_of_read next)
  · exact .separated here sep (digits_of_read next)
termination_by raw.utf8ByteSize - i

theorem Integer.value_iff (raw : String) (v : Nat) : number.value? raw = some v ↔ Integer raw v := by
  unfold number.value? Integer
  rw [ViveProofs.Grammar.Lexer.numeralPrefix_eq]
  cases raw.startsWith "0x" <;> cases raw.startsWith "0b" <;> exact ⟨digits_of_read, Digits.read⟩

def integer (raw : String) : Bool := (number.value? raw).isSome

theorem integer_iff (raw : String) : integer raw = true ↔ ∃ n, Integer raw n := by
  simp [integer, Option.isSome_iff_exists, Integer.value_iff]

end ViveProofs.Grammar.Lexical

namespace ViveProofs.Text
open Grammar.Lexical (DigitAt Digits Integer)
open Grammar.Lexer (Ascii)

private theorem decimal_digits (h : Suffix raw i cs) (ne : cs ≠ []) (ds : ∀ c ∈ cs, Digit c) (acc : Nat) :
    Digits raw none i acc (cs.foldl decimalStep acc) := by
  induction cs generalizing i acc with
  | nil => contradiction
  | cons c cs ih =>
    have dc := ds c (.head _)
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at dc
    have small : Ascii c := by unfold Ascii; omega
    have d : DigitAt raw none i (c.toNat - 48) := by
      refine ⟨h.inside, ?_⟩
      rw [h.getByte,small.lead]
      simp [Grammar.Lexical.digitValue,small.value,dc]
    have after := h.forward small
    simp only [List.foldl_cons]
    cases cs with
    | nil => exact .last d after.empty
    | cons x xs => exact .more d (ih after (by simp) (fun k member => ds k (.tail _ member)) _)

/-- A plain decimal spelling denotes the same natural number in Surface. -/
theorem Natural.integer (h : Natural raw n) : Integer raw n := by
  have no (c : Char) (invalid : ¬ Digit c) : ¬raw.startsWith (String.mk ['0',c]) := by
    intro yes
    obtain ⟨tail,eq⟩ := (startsWith_iff ..).mp yes
    exact invalid (h.digits c (by rw [eq]; simp))
  have noX : ¬raw.startsWith "0x" := no 'x' (by unfold Digit; decide)
  have noB : ¬raw.startsWith "0b" := no 'b' (by unfold Digit; decide)
  rw [Integer,if_neg noX,if_neg noB,←h.value]
  exact decimal_digits (Suffix.start raw) h.present h.digits 0

end ViveProofs.Text
