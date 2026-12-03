-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Semantics

/-! An unsigned nominal domain contributes at most two entry guards.
    Interpreting them checks membership in its mathematical interval. -/
namespace ViveProofs.Expressions
open Vive.Core Vive.Compiler.Correspondence
open Vive.Surface (NumericDomain)

def Unsigned (d : NumericDomain) := 0 ≤ d.lower ∧ d.lower ≤ d.upper ∧ d.upper < 2^64

instance (d : NumericDomain) : Decidable (Unsigned d) := by
  unfold Unsigned
  infer_instance

def inRange (d : NumericDomain) (x : UInt64) : Bool :=
  decide (d.lower ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ d.upper)

def tests (d : NumericDomain) (sym : Symbol) : List Action :=
  (if d.lower > 0 then [Action.test .le (.word d.lower.toNat.toUInt64) sym] else []) ++
  (if d.upper < 2^64-1 then [Action.test .le sym (.word d.upper.toNat.toUInt64)] else [])

/-- A sequence of checks preserves earlier words when it passes.
    Refusal stops the procedure before the continuation. -/
def Checks (env : Env) (actions : List Action) (pass : Bool) :=
  ∀ {p policy answer rest m ok out final}, Evaluation p policy answer (actions ++ rest) env m ok out final →
    if pass then ∃ next, Arithmetic.Extension env next actions.length ∧
      Evaluation p policy answer rest next m ok out final
    else ok = false ∧ out = none ∧ final = m

theorem Checks.nil (env : Env) : Checks env [] true := by
  intro p policy answer rest m ok out final run
  exact ⟨env, Arithmetic.Extension.refl env, run⟩

theorem Checks.append (a : Checks env lhs left)
    (b : ∀ {mid}, Arithmetic.Extension env mid lhs.length → Checks mid rhs right) :
    Checks env (lhs ++ rhs) (left && right) := by
  intro p policy answer rest m ok out final run
  rw [List.append_assoc] at run
  cases left with
  | false => exact a run
  | true =>
    obtain ⟨mid, first, tail⟩ := a run
    cases right with
    | false => exact b first tail
    | true =>
      obtain ⟨next, second, rest⟩ := b first tail
      exact ⟨next, ⟨by simp [first.size, second.size, Nat.add_assoc],
        fun h => second.holds (first.holds h)⟩, rest⟩

private theorem Checks.le (x : Arithmetic.Holds env a u) (y : Arithmetic.Holds env b v) :
    Checks env [.test .le a b] (decide (u.toNat ≤ v.toNat)) := by
  intro p policy answer rest m ok out final run
  have check := Arithmetic.test x y run
  simp only [IR.Cmp.eval, decide_eq_true_eq, UInt64.le_iff_toNat_le] at check ⊢
  by_cases pass : u.toNat ≤ v.toNat
  · simp only [pass, ↓reduceIte] at check ⊢
    exact ⟨_, (Arithmetic.Extension.refl env).push _, check⟩
  · simpa only [pass, ↓reduceIte] using check

private theorem bound_exact {k : Int} (lo : 0 ≤ k) (hi : k < 2^64) :
    (k.toNat.toUInt64.toNat : Int) = k := by
  simp only [UInt64.toNat_ofNat']
  omega

private theorem lower (d : Unsigned domain) (held : Arithmetic.Holds env sym word) :
    Checks env (if domain.lower > 0 then [.test .le (.word domain.lower.toNat.toUInt64) sym] else [])
      (decide (domain.lower ≤ (word.toNat : Int))) := by
  by_cases positive : domain.lower > 0
  · rw [if_pos positive]
    have same := bound_exact d.1 (Int.lt_of_le_of_lt d.2.1 d.2.2)
    have iff_ : domain.lower ≤ (word.toNat : Int) ↔ domain.lower.toNat.toUInt64.toNat ≤ word.toNat := by
      omega
    simp only [iff_]
    exact Checks.le rfl held
  · have valid : domain.lower ≤ (word.toNat : Int) := by omega
    simpa only [if_neg positive, decide_eq_true valid] using Checks.nil env

private theorem upper (d : Unsigned domain) (held : Arithmetic.Holds env sym word) :
    Checks env (if domain.upper < 2^64-1 then [.test .le sym (.word domain.upper.toNat.toUInt64)] else [])
      (decide ((word.toNat : Int) ≤ domain.upper)) := by
  by_cases narrow : domain.upper < 2^64-1
  · rw [if_pos narrow]
    have same := bound_exact (Int.le_trans d.1 d.2.1) d.2.2
    have iff_ : (word.toNat : Int) ≤ domain.upper ↔ word.toNat ≤ domain.upper.toNat.toUInt64.toNat := by
      omega
    simp only [iff_]
    exact Checks.le held rfl
  · have valid : (word.toNat : Int) ≤ domain.upper := by
      have := word.toNat_lt
      omega
    simpa only [if_neg narrow, decide_eq_true valid] using Checks.nil env

/-- When both bounds fit the unsigned representation, each omitted test is
    true for all words and each emitted test compares its exact endpoint. -/
theorem tests_check (d : Unsigned domain) (held : Arithmetic.Holds env sym word) :
    Checks env (tests domain sym) (inRange domain word) := by
  simp only [tests, inRange, Bool.decide_and]
  exact Checks.append (lower d held) fun ext => upper d (ext.holds held)

end ViveProofs.Expressions
