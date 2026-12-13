-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.CallJson
import ViveProofs.Wire.Decimal

/-! S-TOOL-001. The specification is on JSON values after decoding. A JSON
    number carries a mantissa and a decimal exponent. -/

namespace ViveProofs.Wire
open Lean Vive.Surface.Driver

def Small (n : Int) : Prop := -(2^53-1) ≤ n ∧ n ≤ 2^53-1

/-- The union of the two 64-bit carriers, before choosing the declared type. -/
def InWord (n : Int) : Prop := -(2^63) ≤ n ∧ n < 2^64

/-- Safe integers have a JSON number representation with zero exponent.
    All larger magnitudes require a canonical decimal string. -/
inductive Integer (n : Int) : Json → Prop
  | number (small : Small n) : Integer n (.num ⟨n, 0⟩)
  | text (large : ¬ Small n) (digits : Decimal n s) : Integer n (.str s)

private theorem small_word (h : Small n) : InWord n := by
  unfold Small at h
  unfold InWord
  omega

private theorem number_eq (h : Small n) : integerJson n = .num ⟨n,0⟩ := by
  unfold integerJson
  rw [if_pos]
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact h

private theorem string_eq (h : ¬ Small n) : integerJson n = .str (toString n) := by
  unfold integerJson
  rw [if_neg]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact h

theorem integerJson_iff (n : Int) (v : Json) : Integer n v ↔ v = integerJson n := by
  constructor
  · intro h
    cases h with
    | number small => rw [number_eq small]
    | text large digits => rw [string_eq large, (decimal_iff ..).1 digits]
  · rintro rfl
    by_cases small : Small n
    · rw [number_eq small]
      exact .number small
    · rw [string_eq small]
      exact .text small ((decimal_iff ..).2 rfl)

theorem Integer.unique (a : Integer n v) (b : Integer m v) : n = m := by
  cases a with
  | number _ => cases b; rfl
  | text _ ha =>
    cases b with
    | text _ hb => exact Option.some.inj (ha.parse.symm.trans hb.parse)

private theorem guard_iff (p : Prop) [Decidable p] :
    (∃ x, (guard p : Option Unit) = some x) ↔ p := by
  by_cases h : p <;> simp [guard, h, Alternative.failure]

private theorem strings (s : String) (n : Int) : inputInteger? (.str s) = some n ↔
    s.toInt? = some n ∧ toString n = s ∧ ¬ Small n ∧ InWord n := by
  simp [inputInteger?, guard_iff, Option.bind_eq_some]
  intro _
  simp only [and_assoc, and_congr_right_iff]
  intro _
  change (n < -(2^53-1) ∨ 2^53-1 < n) ∧ InWord n ↔ ¬ Small n ∧ InWord n
  unfold Small InWord
  omega

private theorem numbers (a : JsonNumber) (n : Int) : inputInteger? (.num a) = some n ↔
    a.exponent = 0 ∧ Small a.mantissa ∧ a.mantissa = n := by
  simp [inputInteger?, guard_iff, Option.bind_eq_some]
  intros
  rfl

/-- The reader accepts exactly the specified shape in the union of carriers. -/
theorem inputInteger_iff (v : Json) (n : Int) :
    inputInteger? v = some n ↔ Integer n v ∧ InWord n := by
  constructor
  · intro h
    cases v with
    | str s =>
      obtain ⟨_, eq, large, fits⟩ := (strings s n).1 h
      exact ⟨.text large ((decimal_iff ..).2 eq.symm), fits⟩
    | num a =>
      obtain ⟨m, e⟩ := a
      obtain ⟨rfl, small, rfl⟩ := (numbers ⟨m, e⟩ n).1 h
      exact ⟨.number small, small_word small⟩
    | _ => contradiction
  · rintro ⟨shape, fits⟩
    cases shape with
    | number small => exact (numbers ..).2 ⟨rfl, small, rfl⟩
    | text large digits =>
      exact (strings ..).2 ⟨digits.parse, ((decimal_iff ..).1 digits).symm, large, fits⟩

theorem inputInteger_roundTrip (n : Int) (fits : InWord n) :
    inputInteger? (integerJson n) = some n :=
  (inputInteger_iff ..).2 ⟨(integerJson_iff ..).2 rfl, fits⟩

end ViveProofs.Wire
