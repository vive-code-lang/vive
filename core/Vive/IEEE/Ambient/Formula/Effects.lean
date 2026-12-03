-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Formula.Environment

/-!
# Ordered effects in a native expression

A computation relates the initial state, returned value and final
state. Sequencing threads state through successive evaluations.
For ordinary binary operands the model admits either evaluation
order, keeping each operand's positional role. Logical operators
and conditionals evaluate their condition first and select the
continuation. A primitive or library request carries the formula
style selected from its C scope.
-/

namespace Vive.IEEE.Ambient.Formula

def Run (σ α : Type) := σ → α → σ → Prop

namespace Run

def value (x : α) : Run σ α := fun before v after => v = x ∧ after = before

def thenDo (r : Run σ α) (k : α → Run σ β) : Run σ β := fun before v after =>
  ∃ x middle, r before x middle ∧ k x middle v after

instance : Monad (Run σ) where
  pure := value
  bind := thenDo

def empty : Run σ α := fun _ _ _ => False

def chosen (o : Option α) : Run σ α := fun before x after => o = some x ∧ after = before

def union (r s : Run σ α) : Run σ α := fun before x after => r before x after ∨ s before x after

def pair (a : Run σ α) (b : Run σ β) : Run σ (α × β) :=
  union (do let x ← a; let y ← b; pure (x,y)) (do let y ← b; let x ← a; pure (x,y))

end Run

abbrev Evaluates (σ : Type) (p : Precision) := Run σ (Value p)
abbrev NumberRun (σ : Type) (p : Precision) := Run σ (Raw p)

def number (r : Evaluates σ p) : NumberRun σ p := r >>= fun v => Run.chosen v.number?
def truth (r : Evaluates σ p) : Run σ Bool := r >>= fun v => Run.chosen v.truth?

def numeric (ctx : Context σ) (e : Event) : Run σ UInt64 := fun before w after =>
  e.returns w ∧ ctx.host.numeric ctx.style e before w after

def numerical (ctx : Context σ) (p : Precision) (e : Event) : Evaluates σ p := do
  return .number (bits p (← numeric ctx e))

def library (ctx : Context σ) (call : Math p) : Evaluates σ p := fun before v after =>
  v.kind = call.kind ∧ ctx.host.library ctx.style p call before v after

def argument (ctx : Context σ) (p : Precision) (i : Nat) : Evaluates σ p := do
  return .number (← Run.chosen (ctx.inputs[i]?.bind (Input.number? p)))

def convert (ctx : Context σ) (p : Precision) (kind : InputKind) (i : Nat) : Evaluates σ p := do
  let x ← Run.chosen ctx.inputs[i]?
  if x.kind == kind then numerical ctx p (x.conversion p) else Run.empty

def unaryMinus (a : Evaluates σ p) : Evaluates σ p := do
  return .number (negate p (← number a))

def math1 (ctx : Context σ) (fn : Fin unaryMath.size) (a : Evaluates σ p) : Evaluates σ p := do
  library ctx (.unary fn (← number a))

def mathInteger (ctx : Context σ) (fn : Fin integerMath.size) (a : Evaluates σ p) : Evaluates σ p := do
  library ctx (.integer fn (← number a))

def mathPower (ctx : Context σ) (fn : Fin exponentMath.size) (a : Evaluates σ p) (i : Nat) : Evaluates σ p := do
  let exponent ← Run.chosen (ctx.inputs[i]?.bind Input.exponent?)
  library ctx (.exponent fn (← number a) exponent)

def math2 (ctx : Context σ) (fn : Fin binaryMath.size) (a b : Evaluates σ p) : Evaluates σ p := do
  let (x,y) ← Run.pair (number a) (number b)
  library ctx (.binary fn x y)

def comparison (ctx : Context σ) (op : Comparison) (a b : Evaluates σ p) : Evaluates σ p := do
  let (x,y) ← Run.pair (number a) (number b)
  return .predicate ((← numeric ctx (.compare p op x y)) != 0)

def logicalNot (a : Evaluates σ p) : Evaluates σ p := do return .predicate (!(← truth a))

def branch (condition yes no : Evaluates σ p) : Evaluates σ p := do
  if ← truth condition then yes else no

def logical (op : Logical) (a b : Evaluates σ p) : Evaluates σ p :=
  match op with
  | .conjunction => branch a b (pure (.predicate false))
  | .disjunction => branch a (pure (.predicate true)) b

end Vive.IEEE.Ambient.Formula
