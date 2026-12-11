-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient.Formula
import ViveProofs.Text.Prefix
import ViveProofs.Wire.Decimal
import ViveProofs.CoreSyntax.Header.Clauses

/-! Positional ambient operands have canonical decimal indices.
    A literal bit pattern fits in its declared precision. -/
namespace ViveProofs.Parser.Ambient
open Vive.Source.Ambient (inputIndex bitConstant)
open Vive.IEEE (Precision Expression)

theorem result_map (m : Except String α) (f : α → β) :
    (f <$> m) = .ok y ↔ ∃ x, m = .ok x ∧ f x = y := by
  cases m <;> simp [Functor.map,Except.map]

theorem result_pure (x : α) : (pure x : Except String α) = .ok x := rfl
theorem result_throw (msg : String) : (throw msg : Except String α) = .error msg := rfl

attribute [local simp] CoreSyntax.Header.bind_iff result_map result_pure result_throw

private theorem drop_x (s : String) : ("x" ++ s).drop 1 = s := by
  apply String.ext
  rw [Text.drop_eq]
  rfl

private theorem decimal (n : Nat) : (toString n).toNat? = some n :=
  (show Wire.Numeral n (toString n).toList from (Wire.decimal_iff (.ofNat n) (toString n)).mpr rfl).parse

@[simp] theorem input_iff : inputIndex name = .ok n ↔ name = "x" ++ toString n := by
  constructor
  · unfold inputIndex
    cases h : (name.drop 1).toNat? with
    | none => simp
    | some m =>
      by_cases same : name = "x" ++ toString m <;> simp [same]
      intro eq; rw [eq]
  · rintro rfl
    simp [inputIndex,drop_x,decimal]

def width : Precision → Nat
  | .binary32 => 32
  | .binary64 => 64

@[simp] theorem bits_iff : bitConstant p n = .ok out ↔ n < 2 ^ width p ∧ Expression.bits n.toUInt64 = out := by
  cases p <;> simp [bitConstant,width,Precision.width,Precision.exponentBits,Precision.fractionBits] <;> split <;> simp_all <;> try omega

theorem bits_value (fits : n < 2 ^ width p) : n.toUInt64.toNat = n := by
  apply Nat.mod_eq_of_lt
  cases p <;> simp [width] at fits <;> omega

end ViveProofs.Parser.Ambient
