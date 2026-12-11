-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Construct
import ViveProofs.Inference.Bodies.Records.Procedure
import ViveProofs.Inference.Bodies.Records.Projection

/-! The full field and constructor term judgment
    generates the principal nominal type, including
    results of procedures and their field paths. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

theorem scalar_typing (h : ScalarTerm e) : typing env e = fun path w => Equations e path w.locals := by
  induction h with
  | literal => funext p w t ds; simp [typing,literal,Equations,Rule.anchor]
  | boolean => funext p w t ds; simp [typing,boolean,Equations,Rule.anchor,eq_comm]
  | name => funext p w t ds; exact propext name_iff
  | unary op _ ih => rw [unary_iff op,ih]; rfl
  | binary op _ _ l r => rw [binary_iff op,l,r]; rfl

structure Reads (env : TypeEnv) (allowed : Token → Prop) (e : Expr) : Prop where
  value : Generates (expression e) (typing env e) (basis env allowed)
  seed : Seeds e (typing env e) (basis env allowed)

theorem Reads.expected (h : Reads env allowed e) : InContext e (typing env e) (basis env allowed) := h.seed.context

private theorem base (h : ScalarTerm e) : Reads env allowed e := by
  constructor
  · intro q ctx
    rw [scalar_typing h]
    exact (scalar_generates h q ctx.ready).congr fun _ _ _ => Iff.rfl
  · intro q i ctx lt
    rw [scalar_typing h]
    exact (scalar_seeds h q i ctx.ready lt).congr fun _ _ _ => Iff.rfl

private theorem separate (term : Generates (expression e) (typing env e) (basis env allowed)) (no : isLiteral e = false)
    (eq : ∀ i, expressionCore e (some i) = expressionCore e none) : Reads env allowed e := by
  refine ⟨term,?_⟩
  intro q i ctx _
  rw [eq,←expression_none]
  exact (term q ctx).congr (by simp [seeded,Basis.withType,no])

private theorem contextual (no : isLiteral e = false)
    (read : ∀ q, Context env allowed q → ∀ expected,
      Defines variableRead q (world q) (typing env e q.path) (expressionCore e expected q)) :
    Reads env allowed e := by
  constructor
  · intro q ctx
    rw [expression_none]
    exact read q ctx none
  · intro q i ctx _
    exact (read q ctx (some i)).congr (by simp [seeded,Basis.withType,basis,no])

theorem call_core (ctx : Context env allowed q) (use : allowed n) (expected : Option Var)
    (args_ : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call n args) q.path) (expressionCore (.call n args) expected q) := by
  cases k : constructor? env n.text with
  | some t => exact record_core ctx k expected args_
  | none => exact procedure_core ctx ⟨use,k⟩ expected args_

structure Covered (env : TypeEnv) (allowed : Token → Prop) (e : Expr) : Prop where
  reads : Reads env allowed e
  places : Grounded e → ∀ q, Context env allowed q → Defines variableRead q (world q) (typing env e q.path) (place e q)

private theorem covers (h : Reads env allowed e) (no : (e matches .field ..) = false) : Covered env allowed e := by
  refine ⟨h,?_⟩
  intro g q ctx
  cases g with
  | name => exact lookup_place ctx _
  | boolean | call =>
    rw [ordinary_place ctx,plainPlace.eq_def]
    exact h.value q ctx
  | field => cases no

theorem Term.covered (shape : Term allowed e) : Covered env allowed e := by
  induction shape with
  | literal => exact covers (base .literal) rfl
  | boolean => exact covers (base .boolean) rfl
  | name => exact covers (base .name) rfl
  | unary op _ inner =>
    refine covers ?_ rfl
    apply separate
    · rw [unary_iff op]
      exact unary_generates inner.reads.value _
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | binary op _ _ left right =>
    refine covers ?_ rfl
    apply separate
    · rw [binary_iff op]
      exact numeric_generates op left.reads.value right.reads.value
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | predicate op _ _ left right =>
    refine covers ?_ rfl
    apply separate
    · rw [predicate_iff op]
      exact Predicates.generates op left.reads.value right.reads.value left.reads.expected right.reads.expected
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | call use _ inputs =>
    refine covers ?_ rfl
    exact contextual rfl fun _ ctx expected =>
      call_core ctx use expected (fun a h => (inputs a h).reads.expected)
  | @field n e g _ ordinary h =>
    have local_ (q : Problem) : endpointType? q e n = none := by simp [endpointType?,TypeEnv.endpoint?,ordinary]
    have proc q (ctx : Context env allowed q) := projects ctx g (h.places g q ctx) n (local_ q)
    refine ⟨?_,fun _ => proc⟩
    exact contextual rfl fun q ctx expected =>
      project_core ctx g (proc q ctx) expected (local_ q)

theorem Term.read (shape : Term allowed e) : Reads env allowed e := shape.covered.reads

theorem infer_ground_iff (shape : Term allowed e) (ctx : Context env allowed q) (initial : FreshBody q) :
    Returns (inferValue e q) t ↔ PrincipalType (Alternatives q (world q)) (typing env e q.path) q.env t :=
  (shape.read.value q ctx).close_ground initial

/-- A typed receiver permits any member, including a name that is also
    a bound of a numeric type in the same scope. -/
theorem infer_projection_iff (shape : Term allowed e) (stable : Grounded e)
    (ctx : Context env allowed q) (initial : FreshBody q)
    (receiver : Typed env q.path (world q σ) e ty ds) (member : Token) :
    Returns (inferValue (.field e member) q) t ↔
      PrincipalType (Alternatives q (world q)) (typing env (.field e member) q.path) q.env t := by
  have local_ := typed_receiver (n := member) receiver
  have read := projects ctx stable (shape.covered.places stable q ctx) member local_
  have value := project_core ctx stable read none local_
  rw [←expression_none] at value
  exact value.close_ground initial

theorem infer_ascribed_iff (shape : Term allowed e) (ctx : Context env allowed q)
    (initial : FreshBody q) (ordinary : Ordinary q.env ty) :
    Returns ((expectType e ty >>= readType e.site) q) t ↔
      PrincipalType (Alternatives q (world q)) (ascribed (typing env e q.path) ty) q.env t :=
  (shape.read.expected.ascribed ctx ordinary).close_ground initial

end ViveProofs.Inference.Bodies.Records
