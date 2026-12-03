-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Numeric
import ViveProofs.Inference.Monomorphic

/-! Declarative typing for a fragment of resolved scalar expressions.
    Equations admit arbitrary ground assignments, including choices for
    unannotated literals. Type restrictions are tested only after the
    equations determine a unique nominal identity for every demand. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification NumericRequirements

/-- Resolved expressions with literals, ordinary local reads, negation,
    arithmetic, bitwise operations, wrapping or ordered comparison. -/
inductive ScalarTerm : Expr → Prop where
  | literal : ScalarTerm (.literal site n)
  | boolean : ScalarTerm (.boolean site value)
  | name : ScalarTerm (.name name)
  | unary (operator : op.text = "!" ∨ op.text = "-") (arg : ScalarTerm a) : ScalarTerm (.unary op a)
  | binary (operator : NumericOperator op.text) (left : ScalarTerm a) (right : ScalarTerm b) :
      ScalarTerm (.binary op a b)

/-- A typing uses the lexical names, the syntax and ground types. Its
    obligations refer to authored operator sites in evaluation order. -/
def Equations : Expr → Ground
  | .literal .. => fun _ => Rule.anchor none
  | .boolean .. => fun _ => Rule.anchor (some boolTy)
  | .name n => fun _ => Rule.local n.text
  | .unary t a => (Equations a).unary (unaryRule t a)
  | .binary t a b => (Equations a).binary (Equations b) (binaryRule t)
  | _ => fun _ _ _ _ => False

/-- The production generator represents precisely the source typings.
    Its failure refutes all of them. Its successful store extends each
    typing and records exactly its ordered obligations. -/
theorem scalar_generates (h : ScalarTerm e) : Generates (expression e) (Equations e) := by
  induction h with
  | literal => exact literal_generates _ _
  | boolean => exact boolean_generates _ _
  | name => exact local_generates _
  | unary _ _ ih => exact unary_generates ih _
  | binary op _ _ l r => exact numeric_generates op l r

/-- Inputs may be open. The result and demanded operands must agree in
    every ground typing before any restriction selects a numeric domain. -/
def Infers (inputs : Names → Prop) (path : String) (env : TypeEnv) (binder : Option Ty)
    (e : Expr) (t : Ty) (interval : NumericDomain) : Prop :=
  ∃ needs, IsPrincipal inputs (Equations e path) t needs ∧
    ∀ use ∈ needs, use.permits env binder interval

def inferValue (e : Expr) : Solve Ty := expression e >>= readType e.site

/-- Exact characterization of expression generation, constraint closure
    and the result lookup used in elaboration. The inputs of the source
    relation are all lexical assignments represented by the entering store. -/
theorem infer_value_iff (h : ScalarTerm e) (ready : Ready q) (empty : q.constraints = #[])
    (hints : q.defaults = #[]) (normal : Normalized q.needs) (legal : Legal d) :
    Accepted (inferValue e q) t d ↔ q.needs.accepts d ∧
      Infers (Alternatives q (named q)) q.path q.env q.binder? e t d := by
  rw [inferValue, (scalar_generates h q ready).close empty hints normal legal]
  constructor
  · rintro ⟨ds, unique, permitted, allowed⟩
    exact ⟨permitted, ds, unique, allowed⟩
  · rintro ⟨permitted, ds, unique, allowed⟩
    exact ⟨ds, unique, permitted, allowed⟩

/-- For an ordinary scalar expression, the compiler returns precisely
    the unique type determined by ground lexical inputs and equations
    when all the operand requirements hold. -/
theorem infer_ground_iff (shape : ScalarTerm e) (ready : Ready q) (initial : FreshBody q) :
    Returns (inferValue e q) t ↔ PrincipalType (Alternatives q (named q)) (Equations e q.path) q.env t :=
  (scalar_generates shape q ready).close_ground initial

end ViveProofs.Inference
