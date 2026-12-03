-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Model

/-!
# Exact physical effect of a symbolic conversion instruction

A resolved operand denotes its actual Reference value. Evaluation
of the instruction therefore produces the symbolic destination on
the selected success edge, or the original slots on refusal. The
bit-width test agrees exactly with the binary32 import condition.
Selections use the same lexical word comparison as explicit branches.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)

variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {i : Nat}

def pass (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (a : Action) :=
  match a.test with | none => true | some c => decide (c.holds vars)

def commit (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (slots : Slots) (a : Action) : Slots :=
  match a.write with | none => slots | some (i, expr) => slots.set! i (some (expr.eval vars))

def effect (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (slots : Slots) (a : Action) (mem : Memory) : Effect :=
  if pass vars a then ⟨true, commit vars slots a, mem⟩ else ⟨false, slots, mem⟩

theorem Model.commit (model : Model vars tbl slots) (a : Action) :
    Model vars (update tbl a) (commit vars slots a) := by
  unfold update Conversion.commit
  cases a.write with
  | none => exact model
  | some pair => exact model.put pair.1 pair.2

theorem limits_iff (p : Precision) (x : Term) :
    pass vars ⟨write_, limits p x⟩ ↔ (x.eval vars).toNat < 2 ^ p.width := by
  cases p with
  | binary64 => exact ⟨fun _ => (x.eval vars).toNat_lt, fun _ => rfl⟩
  | binary32 =>
    simp [pass, limits, Test.holds_cmp, IR.Cmp.eval, Term.eval, UInt64.le_iff_toNat_le]
    change (x.eval vars).toNat ≤ 4294967295 ↔ (x.eval vars).toNat < 4294967296
    omega

theorem Model.scalar (model : Model vars tbl slots) (step : scalar? tbl d op = some action) :
    ∃ expr, action.write = some (d, expr) ∧
      scalarResult slots op = .ok (if pass vars action then some (expr.eval vars) else none) := by
  cases op <;> try contradiction
  all_goals simp [scalar?, bind, Option.bind_eq_some] at step
  case fromBits p a =>
    obtain ⟨x, w, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    simp only [limits_iff, scalarResult, model.word w, pure, Except.pure, bind, Except.bind]
    split <;> rfl
  case binary =>
    obtain ⟨_, x, _, y, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult, model.float x, model.float y]
    rfl
  case fma =>
    obtain ⟨_, x, _, y, _, z, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult, model.float x, model.float y, model.float z]
    rfl
  case bits =>
    obtain ⟨_, got, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult, model.float got, bits_value]
    rfl
  all_goals
    obtain ⟨_, got, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult]
    first | rw [model.float got] | rw [model.word got] | rw [model.live got]
    rfl

theorem Model.effect (model : Model vars tbl slots) (step : action? tbl op = some a) :
    runOp policy slots m op = .ok (effect vars slots a m) := by
  cases op <;> try contradiction
  case scalar =>
    obtain ⟨expr, e, result⟩ := model.scalar step
    unfold Conversion.effect
    rw [runOp, result]
    split <;> simp [Conversion.commit, e, bind, Except.bind, pure, Except.pure]
  all_goals simp [action?, bind, Option.bind_eq_some] at step
  case set | countZeros =>
    obtain ⟨_, got, rfl⟩ := step
    rw [runOp, model.word got]
    rfl
  case bin =>
    obtain ⟨_, x, _, y, rfl⟩ := step
    rw [runOp, model.word x, model.word y]
    rfl
  case cmp op _ _ =>
    obtain ⟨a, x, b, y, rfl⟩ := step
    rw [runOp, model.word x, model.word y]
    simp only [Conversion.effect, pass, Test.holds_cmp, decide_eq_true_eq, Conversion.commit, bind, Except.bind, pure, Except.pure]
    cases op.eval (a.eval vars) (b.eval vars) <;> rfl
  case select op _ _ _ _ _ =>
    obtain ⟨a, x, b, y, _, t, _, n, rfl⟩ := step
    cases win : op.eval (a.eval vars) (b.eval vars) <;>
      simp [runOp, model.word x, model.word y, model.word t, model.word n, win,
        Conversion.effect, Conversion.commit, pass, assign, Expression.eval, Term.eval_choose, Test.holds_cmp,
        bind, Except.bind, pure, Except.pure]

end ViveProofs.Arithmetic.Conversion
