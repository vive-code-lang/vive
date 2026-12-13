-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Progress
import ViveProofs.Arithmetic.Packed.Evaluation

/-! S-EXPR-001 / VC-001. The specification evaluates the original
    Surface tree by name. Refusal in an operand ends evaluation there.
    Symbolic values and action rows enter only in the simulation proof. -/
namespace ViveProofs.Expressions
open Vive.Compiler.Correspondence
open Vive.Surface (Expr)
open Vive.Core.IR (LaneOp LaneWidth)

abbrev Variables := String → UInt64
abbrev Operator := String → Bool → UInt64 → UInt64 → Option UInt64

/-- The syntactic fragment. Resolution and operator support follow from
    a successful expression certificate. -/
inductive WordTree : Expr → Prop where
  | name : WordTree (.name token)
  | literal : WordTree (.literal site n)
  | unary (arg : WordTree a) : WordTree (.unary token a)
  | binary (left : WordTree a) (right : WordTree b) : WordTree (.binary token a b)
  | packedUnary (chosen : Vive.Surface.Lanes.parse? token = some fn) (unary : fn.unary)
      (width : LaneWidth.ofBits? bits = some w) (arg : WordTree a) :
      WordTree (.call token ⟨[a, .literal site bits]⟩)
  | packedBinary (chosen : Vive.Surface.Lanes.parse? token = some fn) (binary : fn.unary = false)
      (width : LaneWidth.ofBits? bits = some w) (left : WordTree a) (right : WordTree b) :
      WordTree (.call token ⟨[a, b, .literal site bits]⟩)
  | propagate (call : WordTree (.call token args)) : WordTree (.propagate mark (.call token args))

def packedValue (fn : LaneOp) (w : LaneWidth) (x y : UInt64) : UInt64 :=
  (ViveProofs.Arithmetic.Packed.meaning fn w x.toNat y.toNat).toUInt64

/-- Evaluate operands from left to right. The intermediate value is
    subject to the mode of its own operator before its parent runs. -/
def eval (op : Operator) (wrap : Bool) (vars : Variables) (e : Expr) : Option UInt64 :=
  match e with
  | .name token => some (vars token.text)
  | .literal _ n => if n < 2^64 then some n.toUInt64 else none
  | .unary token a => do
    if token.text == "~" then op "^" wrap (← eval op wrap vars a) (-1)
    else if token.text != "-" then none else op token.text wrap 0 (← eval op wrap vars a)
  | .binary token a b => do
    let x ← eval op wrap vars a
    let y ← eval op wrap vars b
    op token.text wrap x y
  | .call token ⟨[a, .literal _ bits]⟩ => do
    let fn ← Vive.Surface.Lanes.parse? token
    guard fn.unary
    let w ← LaneWidth.ofBits? bits
    return packedValue fn w (← eval op wrap vars a) 0
  | .call token ⟨[a, b, .literal _ bits]⟩ => do
    let fn ← Vive.Surface.Lanes.parse? token
    guard (!fn.unary)
    let w ← LaneWidth.ofBits? bits
    let x ← eval op wrap vars a
    let y ← eval op wrap vars b
    return packedValue fn w x y
  | .propagate _ (.call token args) => eval op wrap vars (.call token args)
  | _ => none
termination_by sizeOf e

/-- Every visible source name denotes the same word in the symbolic environment. -/
def Binds (st : Expression.State) (env : Env) (vars : Variables) :=
  ∀ {name sym}, st.vars[name]? = some sym → Arithmetic.Holds env sym (vars name)

structure Emits (before after : Expression.State) (actions : List Action) : Prop where
  vars : after.vars = before.vars
  actionsEq : after.actions.toList = before.actions.toList ++ actions
  pure : actions.all Action.pure = true

/-- The next symbolic value will use the row following this expression.
    Values captured before the expression remain available to its parent. -/
structure Advances (env next : Env) (st : Expression.State) : Prop where
  size : next.size = st.actions.size + 1
  holds : ∀ {s x}, Arithmetic.Holds env s x → Arithmetic.Holds next s x

/-- Simulate one subexpression in an arbitrary enclosing evaluation. -/
def Simulates (env : Env) (st : Expression.State) (actions : List Action) (sym : Symbol)
    (res : Option UInt64) :=
  ∀ {p policy answer rest m ok out final}, Evaluation p policy answer (actions ++ rest) env m ok out final →
    match res with
    | none => ok = false ∧ out = none ∧ final = m
    | some w => ∃ next, Advances env next st ∧ Arithmetic.Holds next sym w ∧
        Evaluation p policy answer rest next m ok out final

def OperatorSound (op : Operator) :=
  ∀ {framed wrap token a b s sym st}, (Expression.binary framed wrap token a b).run s = .ok (sym,st) →
    ∃ actions, Emits s st actions ∧ ∀ {env x y}, env.size = s.actions.size + 1 →
      Arithmetic.Holds env a x → Arithmetic.Holds env b y →
      Simulates env st actions sym (op token wrap x y)

def TreeSound (op : Operator) :=
  ∀ {c e s sym st}, WordTree e → (Expression.expr c e).run s = .ok (sym,st) →
    ∃ actions, Emits s st actions ∧ ∀ {env vars}, env.size = s.actions.size + 1 →
      Binds s env vars → Simulates env st actions sym (eval op c.wrapping vars e)

end ViveProofs.Expressions
