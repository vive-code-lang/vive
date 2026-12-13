-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Variation
import ViveProofs.Arithmetic.Conversion.Permitted.Values
import ViveProofs.Arithmetic.Floating.Options

/-!
# Classifying all permitted terminal values

`Alternatives` records either identical observations or two quiet
NaNs at the designated precision and carrier. A numerical
expression has exactly those alternatives around its reference
value. A decision tree with a common variation class across
successful leaves has the same property. Refusal is determined
entirely by the control tests and has a unique observation.
-/

namespace ViveProofs.Arithmetic.Conversion.Permitted

open Vive.Core Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Floating (Calculates Root Quiet)
variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {p : Precision} {kind : Variation}

def Alternatives (kind : Variation) (ref actual : Option Value) :=
  ref = actual ∨ match kind with
  | .fixed => False
  | .nan c p => ∃ x y, ref = some (c.value p x) ∧ actual = some (c.value p y) ∧ Quiet p x ∧ Quiet p y

theorem Alternatives.of_none : Alternatives kind none actual ↔ actual = none := by
  cases kind <;> simp [Alternatives, eq_comm]

theorem injective (c : Carrier) {x y : Raw p} (h : c.value p x = c.value p y) : x = y := by
  cases c with
  | typed => simpa [Carrier.value] using h
  | word =>
    apply BitVec.eq_of_toNat_eq
    have e := congrArg UInt64.toNat (Value.word.inj h)
    simpa only [Floating.word_exact] using e

theorem numerical (c : Carrier) (t : FloatTerm) :
    (∃ raw, v = some (c.value p raw) ∧ Calculates Root.permitted vars p t raw) ↔
      Alternatives (c.variation p t) (some (c.value p (t.eval vars p))) v := by
  constructor
  · rintro ⟨raw,rfl,ok⟩
    rcases Calculates.options.mp ok with eq|⟨can,q,r⟩
    · exact .inl (eq ▸ rfl)
    · simp only [Alternatives,Carrier.variation,can,↓reduceIte]
      exact .inr ⟨_,_,rfl,rfl,q,r⟩
  · rintro (rfl|varied)
    · exact ⟨_,rfl,(Floating.calculates ..).allowed⟩
    cases can : t.variableNaN
    · simp [Carrier.variation,can] at varied
    · simp only [Carrier.variation,can,↓reduceIte] at varied
      obtain ⟨x,y,ref,actual,left,right⟩ := varied
      have eq := injective c (Option.some.inj ref)
      rw [←eq] at left
      exact ⟨y, actual, Calculates.varied can left right⟩

theorem expression_iff (t : Expression) : Allows Root.permitted vars t v ↔ Alternatives t.variation (some (t.eval vars)) v := by
  cases t with
  | word | octet =>
    constructor
    · rintro ⟨⟩
      exact .inl rfl
    · rintro (rfl|bad)
      · constructor
      · contradiction
  | fp p term =>
    apply Iff.trans _ (numerical .typed term)
    exact ⟨Allows.float, fun ⟨_,e,x⟩ => e.symm ▸ .fp x⟩
  | encoded p term =>
    apply Iff.trans _ (numerical .word term)
    exact ⟨Allows.pattern, fun ⟨_,e,x⟩ => e.symm ▸ .encoded x⟩

theorem outcome_iff (t : Tree) (shape : kind.applies t) :
    Outcome Root.permitted vars t v ↔ Alternatives kind (t.eval vars) v := by
  induction t with
  | reject => exact Alternatives.of_none.symm
  | accept expr =>
    have same : kind = expr.variation := eq_of_beq shape
    rw [same]
    exact expression_iff expr
  | branch test _ _ ix iy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp shape
    by_cases pass : test.holds vars <;> simp only [Outcome, Tree.eval, pass, ↓reduceIte]
    · exact ix a
    · exact iy b

end ViveProofs.Arithmetic.Conversion.Permitted
