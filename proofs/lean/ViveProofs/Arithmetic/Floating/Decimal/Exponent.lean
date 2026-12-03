-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Normalize
import ViveProofs.Text.Signed
import ViveProofs.Text.Split

/-!
# Recovering the decimal exponent from the original spelling

The exponent marker is optional and case-insensitive. Its
nonempty decimal run can have no sign, a plus, or a minus.
The actual normalization and split yield the unchanged
mantissa, with the exact integer exponent from that run.
For an omitted power the extracted exponent is zero.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

def readExponent (parts : List String) := ((parts[1]?.getD "0").replace "+" "").toInt!

private theorem int_value (h : Text.Signed text n) : text.toInt! = n := by
  have value := Text.decimalInt_iff.mpr h
  have nonempty : text ≠ "-" := by
    intro e
    rw [e, Text.decimalInt_minus] at value
    contradiction
  rw [Text.decimalInt_other nonempty] at value
  simp [String.toInt!, value]

private def signedText (sg : Sign) (digits : List Char) :=
  if sg = .minus then "-" ++ String.mk digits else String.mk digits

private theorem no_positive (sg : Sign) (h : Digits ds) :
    (String.mk (sg.label ++ ds)).replace "+" "" = signedText sg ds := by
  have remove := Text.replace_scalar (String.mk (sg.label ++ ds)) "" '+'
  change ((String.mk (sg.label ++ ds)).replace "+" "").toList = Text.substitute '+' [] (sg.label ++ ds) at remove
  have unchanged := Text.substitute_absent (ys := []) (no_plus h)
  have same : Text.substitute '+' [] (sg.label ++ ds) = (signedText sg ds).toList := by
    cases sg <;> simp [Sign.label, signedText, unchanged] <;> rfl
  exact congrArg String.mk (remove.trans same)

theorem sign_value (sg : Sign) (yes : ds ≠ []) (digits : Digits ds) :
    ((String.mk (sg.label ++ ds)).replace "+" "").toInt! = sg.power (number ds) := by
  have n : Text.Natural (String.mk ds) (number ds) := ⟨yes,digits,rfl⟩
  rw [no_positive sg digits]
  unfold signedText Sign.power
  split
  · exact int_value (.minus n)
  · exact int_value (.plain n)

theorem default_exponent : ("0".replace "+" "").toInt! = 0 :=
  sign_value .plain (ds := ['0']) (by decide) (by simp [Digits, Text.Digit])

private theorem normalized_label (sg : Sign) : normalized sg.label = sg.label := by cases sg <;> decide

theorem exponent_clean (marker : c = 'e' ∨ c = 'E') (s : Sign) (h : Run ds) :
    normalized (c :: (s.label ++ ds)) = 'e' :: (s.label ++ erase ds) := by
  have keep : c ≠ '_' := by rcases marker with rfl|rfl <;> decide
  have lower : c.toLower = 'e' := by rcases marker with rfl|rfl <;> decide
  rw [normalized_cons _ _ keep, lower, normalized_append, normalized_label, normalize_run h]

theorem split_power (power : Exponent tail val) (body : List Char) (clean : 'e' ∉ body) :
    let parts := (String.mk (body ++ normalized tail)).splitOn "e"
    parts.head! = String.mk body ∧ readExponent parts = val := by
  cases power with
  | absent =>
    have fields : (String.mk body).splitOn "e" = [String.mk body] := (Text.splitOn_one _ 'e').mpr ⟨rfl,clean⟩
    simp only [show normalized [] = [] from rfl, List.append_nil, fields]
    exact ⟨rfl, default_exponent⟩
  | @write c ds marker sg digits =>
    obtain ⟨present, ds_⟩ := run_erased digits
    have end_ : 'e' ∉ sg.label ++ erase ds := by
      have absent := no_e ds_
      cases sg <;> simp [Sign.label, absent]
    have fields : (String.mk (body ++ 'e' :: (sg.label ++ erase ds))).splitOn "e" =
        [String.mk body, String.mk (sg.label ++ erase ds)] :=
      (Text.splitOn_two _ 'e').mpr ⟨rfl, clean, end_⟩
    simp only [exponent_clean marker sg digits, fields]
    exact ⟨rfl, sign_value sg present ds_⟩

end ViveProofs.Arithmetic.Floating.Decimal
