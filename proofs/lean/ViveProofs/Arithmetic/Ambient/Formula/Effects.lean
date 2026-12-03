-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Formula.Meaning
import ViveProofs.Arithmetic.Ambient.Operands

/-!
# Sequencing, selection, and short-circuit behavior

The evaluation relation threads the state through its result. A
conditional executes its selected arm after its predicate. Each
short-circuit exit returns at the predicate state, with no effects
from the other operand. Operand pairs admit either full evaluation
order before the shared primitive.
-/

namespace ViveProofs.Arithmetic.Ambient.Formula

open Vive.IEEE Vive.IEEE.Ambient Vive.IEEE.Ambient.Formula

theorem bind_iff (a : Run σ α) (b : α → Run σ β) :
    (a >>= b) start value stop ↔ ∃ x mid, a start x mid ∧ b x mid value stop := Iff.rfl

theorem pure_iff (x : α) : (pure x : Run σ α) start value stop ↔ value = x ∧ stop = start := Iff.rfl

theorem value_bind (x : α) (k : α → Run σ β) : (pure x >>= k) = k x := by
  funext start value stop
  simp [bind_iff,pure_iff,and_assoc,exists_and_left]

theorem chosen (x : α) : Run.chosen (σ := σ) (some x) = pure x := by
  funext start v stop
  simp [Run.chosen, pure_iff, eq_comm]

theorem chosen_value (x : α) (f : α → β) :
    (do return f (← Run.chosen (some x)) : Run σ β) = pure (f x) := by simp [chosen,value_bind]

theorem pair_iff (a : Run σ α) (b : Run σ β) :
    Run.pair a b start (x,y) stop ↔ (∃ mid, a start x mid ∧ b mid y stop) ∨ (∃ mid, b start y mid ∧ a mid x stop) := by
  simp only [Run.pair, Run.union, bind_iff, pure_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨_,mid,a,_,_,b,⟨rfl,rfl⟩,rfl⟩|⟨_,mid,b,_,_,a,⟨rfl,rfl⟩,rfl⟩)
    · exact .inl ⟨mid,a,b⟩
    · exact .inr ⟨mid,b,a⟩
  · rintro (⟨mid,a,b⟩|⟨mid,b,a⟩)
    · exact .inl ⟨_,mid,a,_,_,b,⟨rfl,rfl⟩,rfl⟩
    · exact .inr ⟨_,mid,b,_,_,a,⟨rfl,rfl⟩,rfl⟩

theorem truth_iff (a : Evaluates σ p) : truth a start b stop ↔ a start (.predicate b) stop := by
  change (∃ v mid, a start v mid ∧ v.truth? = some b ∧ stop = mid) ↔ _
  constructor
  · rintro ⟨v,_,h,eq,rfl⟩
    cases v <;> cases eq
    exact h
  · exact fun h => ⟨_,stop,h,rfl,rfl⟩

theorem number_iff (a : Evaluates σ p) : number a start x stop ↔ a start (.number x) stop := by
  change (∃ v mid, a start v mid ∧ v.number? = some x ∧ stop = mid) ↔ _
  constructor
  · rintro ⟨v,_,h,eq,rfl⟩
    cases v <;> cases eq
    exact h
  · exact fun h => ⟨_,stop,h,rfl,rfl⟩

theorem branch_iff (test x y : Evaluates σ p) : branch test x y start v stop ↔
    (∃ mid, test start (.predicate true) mid ∧ x mid v stop) ∨
    (∃ mid, test start (.predicate false) mid ∧ y mid v stop) := by
  simp [branch,bind_iff,truth_iff,or_comm]

theorem conjunction (x y : Evaluates σ p) : logical .conjunction x y start v stop ↔
    (∃ mid, x start (.predicate true) mid ∧ y mid v stop) ∨
      (x start (.predicate false) stop ∧ v = .predicate false) := by
  simp [logical,branch_iff,pure_iff]

theorem disjunction (x y : Evaluates σ p) : logical .disjunction x y start v stop ↔
    (x start (.predicate true) stop ∧ v = .predicate true) ∨
      (∃ mid, x start (.predicate false) mid ∧ y mid v stop) := by
  simp [logical,branch_iff,pure_iff]

theorem negative_value (x : Raw p) : unaryMinus (pure (.number x) : Evaluates σ p) = pure (.number (negate p x)) := by
  simp [unaryMinus, number, value_bind, Formula.Value.number?, chosen]

end ViveProofs.Arithmetic.Ambient.Formula
