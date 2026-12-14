-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer
import ViveProofs.Grammar.Identifier
import ViveProofs.Text.Prefix

/-! The scanner may test a leading UTF-8 byte for an ASCII character.
    These tests implement the corresponding tests on the source scalar.
    Advancing by one byte after a successful ASCII test is exact. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

def Ascii (c : Char) : Prop := c.toNat < 128

instance (c : Char) : Decidable (Ascii c) := inferInstanceAs (Decidable (c.toNat < 128))

private theorem narrow : c.val ≤ 127 ↔ Ascii c := by
  change c.val.toNat ≤ 127 ↔ c.val.toNat < 128
  omega

theorem Ascii.size (h : Ascii c) : c.utf8Size = 1 := by
  unfold Char.utf8Size
  change (if c.val ≤ (127 : UInt32) then _ else _) = _
  rw [if_pos (narrow.mpr h)]

theorem Ascii.value (h : Ascii c) : (ascii c).toNat = c.toNat := by
  rw [ascii, Nat.toUInt8, UInt8.toNat_ofNat']
  change _ % 256 = _
  have bound : c.toNat < 128 := h
  omega

theorem Ascii.lead (h : Ascii c) : Text.lead c = ascii c := by
  unfold Text.lead
  simp only [String.utf8EncodeChar, narrow, h, ↓reduceIte, List.getElem_cons_zero]
  rfl

private theorem high (b : UInt8) :
    128 ≤ (b ||| 192).toNat ∧ 128 ≤ (b ||| 224).toNat ∧ 128 ≤ (b ||| 240).toNat := by
  have table : ∀ i : Fin 256,
      128 ≤ (UInt8.ofFin i ||| 192).toNat ∧ 128 ≤ (UInt8.ofFin i ||| 224).toNat ∧
      128 ≤ (UInt8.ofFin i ||| 240).toNat := by decide +kernel
  simpa only [UInt8.ofFin_toFin] using table b.toFin

theorem wide_lead (h : ¬Ascii c) : 128 ≤ (lead c).toNat := by
  unfold lead
  simp only [String.utf8EncodeChar, narrow, h, ↓reduceIte]
  split
  · exact (high _).1
  split
  · exact (high _).2.1
  · exact (high _).2.2

theorem lead_eq (right : Ascii d) : lead c = ascii d ↔ c = d := by
  constructor
  · intro eq
    by_cases left : Ascii c
    · have h : c.toNat = d.toNat := by rw [←left.value, ←right.value, ←left.lead, eq]
      exact Char.ext (UInt32.toNat_inj.mp h)
    · have h := wide_lead left
      rw [eq, right.value] at h
      exact False.elim (Nat.not_le_of_lt right h)
  · intro eq
    rw [eq, right.lead]

theorem lead_beq (d : Char) (hd : Ascii d) : (lead c == ascii d) = (c == d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,lead_eq hd]

theorem lead_between (lo : Ascii a) (hi : Ascii b) :
    ascii a ≤ lead c ∧ lead c ≤ ascii b ↔ a ≤ c ∧ c ≤ b := by
  change (ascii a).toNat ≤ (lead c).toNat ∧ (lead c).toNat ≤ (ascii b).toNat ↔
    a.toNat ≤ c.toNat ∧ c.toNat ≤ b.toNat
  rw [lo.value, hi.value]
  by_cases h : Ascii c
  · rw [h.lead, h.value]
  · have up := wide_lead h
    unfold Ascii at *
    omega

theorem lead_letter (c : Char) : letter (lead c) ↔ Lexical.Initial c := by
  simp only [letter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    lead_eq (d := '_') (by decide),
    lead_between (a := 'A') (b := 'Z') (by decide) (by decide),
    lead_between (a := 'a') (b := 'z') (by decide) (by decide),
    Lexical.Initial, or_assoc]

theorem initial_ascii (h : Lexical.Initial c) : Ascii c := by
  rcases h with ⟨_, up⟩ | ⟨_, up⟩ | rfl
  · exact Nat.lt_of_le_of_lt up (by decide)
  · exact Nat.lt_of_le_of_lt up (by decide)
  · decide

def Digit (pre : Option RadixPrefix) (c : Char) : Prop :=
  ('0' ≤ c ∧ c ≤ (if pre = some .binary then '1' else '9')) ∨ (pre = some .hex ∧ (('A' ≤ c ∧ c ≤ 'F') ∨ ('a' ≤ c ∧ c ≤ 'f')))

instance (pre : Option RadixPrefix) (c : Char) : Decidable (Digit pre c) := by unfold Digit; infer_instance

theorem lead_numeric (pre : Option RadixPrefix) (c : Char) :
    numericDigit (lead c) pre ↔ Digit pre c := by
  rcases pre with _ | (_ | _) <;> simp [numericDigit, digit, hexDigit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte,
    lead_between (a := '0') (b := '1') (by decide) (by decide),
    lead_between (a := '0') (b := '9') (by decide) (by decide),
    lead_between (a := 'A') (b := 'F') (by decide) (by decide),
    lead_between (a := 'a') (b := 'f') (by decide) (by decide),
    Digit, true_and, false_and, or_false, or_assoc]

theorem lead_digit (c : Char) : digit (lead c) ↔ Digit none c := lead_numeric none c

theorem Digit.ascii (h : Digit pre c) : Ascii c := by
  rcases h with ⟨_, up⟩ | ⟨_, (⟨_, up⟩ | ⟨_, up⟩)⟩
  · rcases pre with _ | (_ | _) <;> exact Nat.lt_of_le_of_lt up (by decide)
  all_goals exact Nat.lt_of_le_of_lt up (by decide)

end ViveProofs.Grammar.Lexer

namespace ViveProofs.Text
open Vive.Surface.Lexer ViveProofs.Grammar.Lexer

theorem Suffix.byte (h : Suffix s i (c :: cs)) : byteAt s i = lead c := by
  rw [byteAt, dif_pos h.inside, h.getByte]

theorem Suffix.eof (h : Suffix s i []) : byteAt s i = 0 := by
  simp [byteAt, h.empty]

theorem Suffix.forward (h : Suffix s i (c :: cs)) (small : Ascii c) : Suffix s (i+1) cs := by
  simpa only [small.size] using h.tail

theorem Suffix.head_eq (h : Suffix s i xs) (small : Ascii c) (nz : c.toNat ≠ 0) :
    byteAt s i = ascii c ↔ xs.head? = some c := by
  cases xs with
  | nil =>
    rw [h.eof]
    have zero : (0 : UInt8) ≠ ascii c := by
      intro eq
      apply nz
      rw [←small.value, ←eq]
      rfl
    simp [zero]
  | cons x xs => rw [h.byte, lead_eq small]; simp

theorem Suffix.pair_eq (h : Suffix s i (c :: cs)) (first : Ascii a) (second : Ascii b) (nz : b.toNat ≠ 0) :
    (lead c == ascii a && byteAt s (i+1) == ascii b) ↔ c = a ∧ cs.head? = some b := by
  simp only [Bool.and_eq_true, beq_iff_eq, lead_eq first]
  constructor <;> rintro ⟨rfl, hit⟩
  · exact ⟨rfl, ((h.forward first).head_eq second nz).mp hit⟩
  · exact ⟨rfl, ((h.forward first).head_eq second nz).mpr hit⟩

theorem Suffix.has_digit (h : Suffix s i xs) :
    numericDigit (byteAt s i) pre ↔ ∃ c cs, xs = c :: cs ∧ Digit pre c := by
  cases xs with
  | nil =>
    rw [h.eof]
    rcases pre with _ | (_ | _) <;> simp <;> decide
  | cons c cs => simp [h.byte, lead_numeric]

end ViveProofs.Text

namespace ViveProofs.Grammar.Lexer
open Vive.Surface.Lexer ViveProofs.Text

private theorem starts_two (raw : String) (p : Char) (small : Ascii p) (nz : p.toNat ≠ 0) :
    raw.startsWith (String.mk ['0',p]) ↔ byteAt raw 0 = ascii '0' ∧ byteAt raw 1 = ascii p := by
  rw [startsWith_iff]
  have h := Suffix.start raw
  constructor
  · rintro ⟨cs,eq⟩
    rw [eq] at h
    exact ⟨(h.head_eq (by decide) (by decide)).mpr rfl, ((h.forward (by decide)).head_eq small nz).mpr rfl⟩
  · rintro ⟨first,second⟩
    obtain ⟨cs,eq⟩ := List.head?_eq_some_iff.mp ((h.head_eq (c:='0') (by decide) (by decide)).mp first)
    rw [eq] at h ⊢
    obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp (((h.forward (by decide)).head_eq small nz).mp second)
    exact ⟨tail,rfl⟩

/-- Testing the two ASCII bytes recognizes exactly the lowercase integer prefixes. -/
theorem numeralPrefix_eq (raw : String) :
    Vive.Surface.number.prefix? raw =
      if raw.startsWith "0x" then some .hex else if raw.startsWith "0b" then some .binary else none := by
  have hx : raw.startsWith "0x" ↔ byteAt raw 0 = ascii '0' ∧ byteAt raw 1 = ascii 'x' :=
    starts_two raw 'x' (by decide) (by decide)
  have hb : raw.startsWith "0b" ↔ byteAt raw 0 = ascii '0' ∧ byteAt raw 1 = ascii 'b' :=
    starts_two raw 'b' (by decide) (by decide)
  by_cases zero : byteAt raw 0 = ascii '0' <;> simp [Vive.Surface.number.prefix?,radixAt?,hx,hb,zero]

end ViveProofs.Grammar.Lexer
