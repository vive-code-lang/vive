-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Integer
import ViveProofs.Grammar.Lexer.Numbers
import ViveProofs.Text.Prefix

/-! Bridge the scalar spelling of an integer token to the byte-based
    grammar used to specify its value. The scanner takes the longest
    prefix that spells an integer in the selected radix. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

open Lexical (digitValue_present)

private theorem digit_of_scalar (h : Suffix s i (c :: cs)) (d : Digit pre c) :
    ∃ n, Lexical.DigitAt s pre i n := by
  have yes : (Lexical.digitValue pre (s.getUtf8Byte i h.inside)).isSome := by
    rw [digitValue_present, h.getByte, lead_numeric]
    exact d
  obtain ⟨n, hit⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨n, h.inside, hit⟩

private theorem scalar_of_digit (h : Suffix s i xs) (d : Lexical.DigitAt s pre i n) :
    ∃ c cs, xs = c :: cs ∧ Digit pre c := by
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

private theorem spelled (bytes : Lexical.Digits s pre i n total) (h : Suffix s i xs) : Digits pre xs := by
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

private theorem decoded (n : Nat) (h : Suffix s i xs) (digits : Digits pre xs) :
    ∃ total, Lexical.Digits s pre i n total := by
  cases xs with
  | nil => contradiction
  | cons c cs =>
    obtain ⟨d, tail⟩ := digits
    have next := h.forward d.ascii
    obtain ⟨v, here⟩ := digit_of_scalar h d
    cases tail with
    | nil => exact ⟨_, .last here next.empty⟩
    | digit d ds =>
      obtain ⟨_, result⟩ := decoded (n * Lexical.radix pre + v) next ⟨d, ds⟩
      exact ⟨_, .more here result⟩
    | separated d ds =>
      obtain ⟨_, result⟩ := decoded (n * Lexical.radix pre + v) (next.forward (by decide)) ⟨d, ds⟩
      exact ⟨_, .separated here (sep_of_scalar next) result⟩
termination_by xs.length

private theorem prefix_decoded (eq : text.toList = '0' :: marker p :: cs) :
    Numeral text.toList ↔ ∃ n, Lexical.Digits text (some p) 2 0 n := by
  have start := Suffix.start text
  rw [eq] at start ⊢
  have h : Suffix text 2 cs := (start.forward (by decide)).forward (marker_ascii p)
  exact ⟨fun d => decoded 0 h d.with_prefix, fun ⟨_, d⟩ => .prefixed p (spelled d h)⟩

/-- Scalar digit spelling and byte decoding admit exactly the same numerals. -/
theorem numeral_iff (text : String) : Numeral text.toList ↔ ∃ n, Lexical.Integer text n := by
  unfold Lexical.Integer
  by_cases hx : text.startsWith "0x"
  · simp only [hx, ↓reduceIte]
    obtain ⟨cs,eq⟩ := (startsWith_iff text "0x").mp hx
    exact prefix_decoded (p := .hex) (cs := cs) eq
  simp only [hx, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : text.startsWith "0b"
  · simp only [hb, ↓reduceIte]
    obtain ⟨cs,eq⟩ := (startsWith_iff text "0b").mp hb
    exact prefix_decoded (p := .binary) (cs := cs) eq
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have no : ∀ p cs, text.toList ≠ '0' :: marker p :: cs := by
    intro p cs eq
    cases p with
    | hex => exact hx ((startsWith_iff ..).mpr ⟨cs, eq⟩)
    | binary => exact hb ((startsWith_iff ..).mpr ⟨cs, eq⟩)
  constructor
  · intro d
    have digits : Digits none text.toList := by
      generalize text.toList = xs at d no ⊢
      cases d with
      | decimal h => exact h
      | prefixed _ _ => exact (no _ _ rfl).elim
    exact decoded 0 (Suffix.start text) digits
  · rintro ⟨_,d⟩
    exact .decimal (spelled d (Suffix.start text))

theorem integer_first (h : Lexical.Integer raw n) : raw.front.isDigit := by
  have num := (numeral_iff raw).mpr ⟨n,h⟩
  cases eq : raw.toList with
  | nil => rw [eq] at num; cases num; contradiction
  | cons c cs =>
    have head : raw.front = c := (eq ▸ Suffix.start raw).char
    rw [eq] at num
    simpa [head,Digit,Char.isDigit] using num.first

/-- No longer prefix of this input can be decoded as an integer. -/
theorem longest_decodable (h : Suffix s pos (c :: cs)) (first : Digit none c)
    (int : ¬Lexical.Floating (word s pos (s.getUtf8Byte pos h.inside)).2) :
    Recognized (fun xs => ∃ n, Lexical.Integer (String.mk xs) n)
      (c :: cs) (word s pos (s.getUtf8Byte pos h.inside)) := by
  have eq : (fun xs => ∃ n, Lexical.Integer (String.mk xs) n) = Numeral := by
    funext xs
    exact propext (numeral_iff (String.mk xs)).symm
  rw [eq]
  exact integer_longest h first int

end ViveProofs.Grammar.Lexer
