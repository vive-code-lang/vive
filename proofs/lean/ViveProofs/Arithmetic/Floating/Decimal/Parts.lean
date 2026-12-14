-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Decimal
import ViveProofs.Arithmetic.Floating.Decimal.Syntax

/-! A run extends the coefficient or the exponent depending on the point
    and exponent markers. Separators leave the read state unchanged. -/
namespace ViveProofs.Arithmetic.Floating.Decimal
open Vive.IEEE (Decimal DecimalPart)
open Grammar.Lexer (DigitTail)

private def extend (s : Decimal) (ds : List Char) : Decimal :=
  match s.part with
  | .whole => {s with digits := String.mk (s.digits.data ++ ds)}
  | .fraction => {s with digits := String.mk (s.digits.data ++ ds), fraction := s.fraction + ds.length}
  | _ => {s with exponent := String.mk (s.exponent.data ++ ds)}

private theorem extend_digit (yes : c.isDigit) (s : Decimal) (ds : List Char) :
    extend (s.step c) ds = extend s (c :: ds) := by
  rcases s with ⟨xs, n, ys, part⟩
  cases part <;> simp [extend, Decimal.step, yes, String.data_push, List.append_assoc]
  omega

private theorem tail (h : DigitTail none ds) :
    Digits (erase ds) ∧ ∀ s, ds.foldl Decimal.step s = extend s (erase ds) := by
  induction h with
  | nil =>
    refine ⟨by simp [Digits, erase], fun s => ?_⟩
    rcases s with ⟨a, n, b, k⟩
    cases k <;> simp [erase, extend]
  | @digit c ds d _ ih | @separated c ds d _ ih =>
    have ok : Text.Digit c := by simpa [Grammar.Lexer.Digit, Text.Digit] using d
    have yes : c.isDigit := by simpa [Char.isDigit, Text.Digit] using ok
    have keep : c ≠ '_' := fun e => by subst c; contradiction
    have digits : Digits (c :: erase ds) := by simpa [Digits] using And.intro ok ih.1
    simp only [erase, List.filter_cons, bne_self_eq_false, bne_iff_ne, if_pos keep]
    exact ⟨digits, fun s => (ih.2 (s.step c)).trans (extend_digit yes s _)⟩

private theorem run (h : Run ds) :
    Digits (erase ds) ∧ ∀ s, ds.foldl Decimal.step s = extend s (erase ds) := by
  cases ds with
  | nil => contradiction
  | cons c ds => exact tail (.digit h.1 h.2)

private def parts (s : Decimal) := (s.digits.toList, s.shift)
def collect (text : String) := parts (text.foldl Decimal.step {})

theorem digit_value (s : String) : Decimal.value s = number s.toList :=
  Text.Suffix.foldl (i := 0) (Text.Suffix.start s) _ _

private theorem power (h : Exponent more e) (ds : List Char) (n : Nat) (part : DecimalPart) :
    parts (more.foldl Decimal.step ⟨String.mk ds, n, "", part⟩) = (ds, e - n) := by
  cases h with
  | absent => simp [parts, Decimal.shift, digit_value, number]
  | @write c xs marker sg digits =>
    have mark : ∀ s : Decimal, s.step c = {s with part := .exponent} := by
      rcases marker with rfl|rfl <;> intro s <;> rfl
    rw [List.foldl_cons, mark, List.foldl_append, (run digits).2]
    cases sg <;> simp [Sign.label, Sign.power, Decimal.step, extend, parts, Decimal.shift, digit_value]

theorem Literal.parts (h : Literal text n e) :
    ∃ ds, Digits ds ∧ number ds = n ∧ collect (String.mk text) = (ds, e) := by
  rw [collect, String.foldl, Text.Suffix.foldl (i := 0) (Text.Suffix.start _)]
  simp only [String.toList]
  cases h with
  | whole d x =>
    refine ⟨_, (run d).1, rfl, ?_⟩
    rw [List.foldl_append, (run d).2]
    simpa [extend] using power x _ 0 .whole
  | point d f x =>
    refine ⟨_, (run d).1.append (run f).1, rfl, ?_⟩
    rw [List.foldl_append, (run d).2, List.foldl_cons, List.foldl_append, (run f).2]
    simpa [extend, Decimal.step] using power x _ _ .fraction

theorem Literal.unique (a : Literal text n e) (b : Literal text m t) : n = m ∧ e = t := by
  obtain ⟨ds, _, rfl, x⟩ := a.parts
  obtain ⟨fs, _, rfl, y⟩ := b.parts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (x.symm.trans y)
  exact ⟨rfl, rfl⟩

end ViveProofs.Arithmetic.Floating.Decimal
