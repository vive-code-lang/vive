-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Syntax
import ViveProofs.Text.Map
import ViveProofs.Text.Replace

/-!
# Literal normalization preserves every decimal digit

Removing separators from a lexical run leaves a nonempty sequence
of decimal digits. Each survives lowercasing. The string-level
replacement and lowercase operations implement the corresponding
character-list filter and map, keeping the point and exponent sign
and accepting either case of the exponent marker.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Grammar.Lexer (DigitTail)

variable {ds : List Char}

def normalized (ds : List Char) := (erase ds).map Char.toLower
def cleaned (text : String) := (text.replace "_" "").toLower

theorem stripped (ds : List Char) : Text.substitute '_' [] ds = erase ds := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    by_cases sep : c = '_' <;> simp [Text.substitute_cons, ih, erase, sep]

theorem cleaning (text : String) : (cleaned text).toList = normalized text.toList := by
  have pad := Text.replace_scalar text "" '_'
  change (text.replace "_" "").toList = Text.substitute '_' [] text.toList at pad
  rw [cleaned, String.toLower, Text.map_chars, pad, stripped]
  rfl

theorem normalized_append (xs ys : List Char) : normalized (xs ++ ys) = normalized xs ++ normalized ys := by
  simp [normalized, erase]

theorem normalized_cons (c : Char) (ds : List Char) (keep : c ≠ '_') :
    normalized (c :: ds) = c.toLower :: normalized ds := by simp [normalized, erase, keep]

theorem digit (h : Grammar.Lexer.Digit false d) : Text.Digit d := by simpa [Grammar.Lexer.Digit, Text.Digit] using h

theorem not_separator (h : Text.Digit d) : d ≠ '_' := by
  intro eq
  subst d
  exact (by decide : ¬ ('0' ≤ '_' ∧ '_' ≤ '9')) h

theorem lower_digit (h : Text.Digit d) : d.toLower = d := by
  change 48 ≤ d.toNat ∧ d.toNat ≤ 57 at h
  rw [Char.toLower, if_neg (by omega)]

theorem Digits.prepend (d : Text.Digit c) (h : Digits ds) : Digits (c::ds) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hit
  · exact d
  · exact h _ hit

theorem tail_erased (h : DigitTail false ds) : Digits (erase ds) := by
  induction h with
  | nil => simp [Digits, erase]
  | digit d _ ih | separated d _ ih =>
    have ok := digit d
    simpa [erase, not_separator ok] using ih.prepend ok

theorem run_erased (h : Run ds) : erase ds ≠ [] ∧ Digits (erase ds) := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have ok := digit h.1
    have tail := tail_erased h.2
    have kept : erase (d::ds) = d::erase ds := by simp [erase, not_separator ok]
    exact ⟨by rw [kept]; simp, by rw [kept]; exact tail.prepend ok⟩

theorem normalize_run (h : Run ds) : normalized ds = erase ds := by
  have d := (run_erased h).2
  exact (List.map_congr_left (fun x hx => lower_digit (d x hx))).trans (List.map_id ..)

theorem excludes (digits : Digits ds) (h : ¬Text.Digit c) : c ∉ ds := fun hit => h (digits c hit)

theorem no_e (digits : Digits ds) : 'e' ∉ ds := excludes digits (by unfold Text.Digit; decide)
theorem no_point (digits : Digits ds) : '.' ∉ ds := excludes digits (by unfold Text.Digit; decide)
theorem no_plus (digits : Digits ds) : '+' ∉ ds := excludes digits (by unfold Text.Digit; decide)

end ViveProofs.Arithmetic.Floating.Decimal
