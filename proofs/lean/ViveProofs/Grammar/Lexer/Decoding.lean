-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Integer
import ViveProofs.Grammar.Lexer.Numbers
import ViveProofs.Text.Prefix

/-! Bridge the scalar spelling of an integer token to the byte-based
    grammar used to specify its value. The token chosen by the production
    scanner can always be decoded by the production numeric reader. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

private theorem digitValue_present (hex : Bool) (b : UInt8) :
    (Lexical.digitValue hex b).isSome = numericDigit b hex := by
  have hit (p : Prop) [Decidable p] (n : Nat) (rest : Option Nat) :
      (if p then some n else rest).isSome ↔ p ∨ rest.isSome := by split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  cases hex <;> simp only [Lexical.digitValue, hit, numericDigit, digit, hexDigit, Bool.false_eq_true,
    ↓reduceIte, true_and, false_and, Option.isSome_none, or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc] <;> rfl

private theorem digit_of_scalar (h : Suffix s i (c :: cs)) (d : Digit hex c) :
    ∃ n, Lexical.DigitAt s hex i n := by
  have yes : (Lexical.digitValue hex (s.getUtf8Byte i h.inside)).isSome := by
    rw [digitValue_present, h.getByte, lead_numeric]
    exact d
  obtain ⟨n, hit⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨n, h.inside, hit⟩

private theorem scalar_of_digit (h : Suffix s i xs) (d : Lexical.DigitAt s hex i n) :
    ∃ c cs, xs = c :: cs ∧ Digit hex c := by
  apply h.has_digit.mp
  obtain ⟨inside, hit⟩ := d
  rw [byteAt, dif_pos inside, ←digitValue_present, hit]
  rfl

private theorem sep_of_scalar (h : Suffix s i ('_' :: cs)) : Lexical.SeparatorAt s i := by
  refine ⟨h.inside, ?_⟩
  rw [h.getByte, Ascii.lead (by decide)]
  rfl

private theorem scalar_of_sep (h : Suffix s i xs) (sep : Lexical.SeparatorAt s i) :
    ∃ cs, xs = '_' :: cs := by
  have hit : byteAt s i = ascii '_' := by
    obtain ⟨inside, at_⟩ := sep
    rw [byteAt, dif_pos inside]
    exact UInt8.toNat_inj.mp at_
  have eq := (h.head_eq (c := '_') (by decide) (by decide)).mp hit
  cases xs with
  | nil => contradiction
  | cons c cs => exact ⟨cs, by cases Option.some.inj eq; rfl⟩

private theorem spelled (bytes : Lexical.Digits s hex i n total) (h : Suffix s i xs) : Digits hex xs := by
  induction bytes generalizing xs with
  | last here ends =>
    obtain ⟨c, cs, rfl, d⟩ := scalar_of_digit h here
    have last : cs = [] := by
      by_cases ne : cs = []
      · exact ne
      have := width_pos ne
      have := (h.forward d.ascii).size
      omega
    subst cs
    exact ⟨d, .nil⟩
  | more here _ ih =>
    obtain ⟨c, cs, rfl, d⟩ := scalar_of_digit h here
    have tail := ih (h.forward d.ascii)
    cases cs with
    | nil => contradiction
    | cons _ _ => exact ⟨d, .digit tail.1 tail.2⟩
  | separated here sep _ ih =>
    obtain ⟨c, cs, rfl, d⟩ := scalar_of_digit h here
    have after := h.forward d.ascii
    obtain ⟨cs, rfl⟩ := scalar_of_sep after sep
    have tail := ih (after.forward (by decide))
    cases cs with
    | nil => contradiction
    | cons _ _ => exact ⟨d, .separated tail.1 tail.2⟩

private theorem decoded (n : Nat) (h : Suffix s i xs) (digits : Digits hex xs) :
    ∃ total, Lexical.Digits s hex i n total := by
  cases xs with
  | nil => contradiction
  | cons c cs =>
    obtain ⟨d, tail⟩ := digits
    have next := h.forward d.ascii
    obtain ⟨v, here⟩ := digit_of_scalar h d
    cases tail with
    | nil => exact ⟨_, .last here next.empty⟩
    | digit d ds =>
      obtain ⟨_, result⟩ := decoded (n * Lexical.radix hex + v) next ⟨d, ds⟩
      exact ⟨_, .more here result⟩
    | separated d ds =>
      obtain ⟨_, result⟩ := decoded (n * Lexical.radix hex + v) (next.forward (by decide)) ⟨d, ds⟩
      exact ⟨_, .separated here (sep_of_scalar next) result⟩
termination_by xs.length

/-- A token consists of the scalar digits of a decimal or hexadecimal
    numeral exactly when it admits the integer value judgment. -/
theorem numeral_iff (text : String) : Numeral text.toList ↔ ∃ n, Lexical.Integer text n := by
  let start := Suffix.start text
  unfold Lexical.Integer
  by_cases mode : text.startsWith "0x"
  · obtain ⟨cs, eq⟩ := (startsWith_iff text "0x").mp mode
    change text.toList = '0' :: 'x' :: cs at eq
    rw [eq] at start ⊢
    simp only [mode, ↓reduceIte]
    have h : Suffix text 2 cs := (start.forward (by decide)).forward (by decide)
    exact ⟨fun d => decoded 0 h d.with_hex, fun ⟨_, d⟩ => .hex (spelled d h)⟩
  · simp only [mode, Bool.false_eq_true, ↓reduceIte]
    have no : ∀ cs, text.toList ≠ '0' :: 'x' :: cs :=
      fun cs h => mode ((startsWith_iff ..).mpr ⟨cs, h⟩)
    constructor
    · intro d
      have digits : Digits false text.toList := by
        generalize text.toList = xs at d no ⊢
        cases d with
        | decimal h => exact h
        | hex _ => exact (no _ rfl).elim
      exact decoded 0 start digits
    · rintro ⟨_, d⟩
      exact .decimal (spelled d start)

theorem numeral_reader (t : Vive.Surface.Token) (cursor : Vive.Surface.Cursor) :
    Numeral t.text.toList ↔ ∃ n, (Vive.Surface.number t).finish cursor = .ok (n, cursor) := by
  simp only [Lexical.number_iff, and_true, numeral_iff]

/-- No longer prefix of this input can be decoded as an integer. -/
theorem longest_decodable (h : Suffix s pos (c :: cs)) (first : Digit false c)
    (int : ¬Lexical.Floating (word s mode pos (s.getUtf8Byte pos h.inside)).2) :
    Recognized (fun xs => ∃ n, Lexical.Integer (String.mk xs) n)
      (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  have eq : (fun xs => ∃ n, Lexical.Integer (String.mk xs) n) = Numeral := by
    funext xs
    exact propext (numeral_iff (String.mk xs)).symm
  rw [eq]
  exact integer_longest h first int

end ViveProofs.Grammar.Lexer
