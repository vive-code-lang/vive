-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Procedure
import ViveProofs.Inference.Predicates.Equality

/-! The production expression reader for ordinary calls is sound
    and complete for the joint lexical and procedure judgment, with
    or without a demanded result. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

theorem scalar_typing (h : ScalarTerm e) : typing e = fun path w => Equations e path w.locals := by
  induction h with
  | literal => funext p w t ds; simp [typing,literal,Equations,Rule.anchor]
  | boolean => funext p w t ds; simp [typing,boolean,Equations,Rule.anchor,eq_comm]
  | name => funext p w t ds; exact propext name_iff
  | unary op _ ih => rw [unary_iff op,ih]; rfl
  | binary op _ _ l r => rw [binary_iff op,l,r]; rfl

structure Reads (allowed : Token → Prop) (e : Expr) : Prop where
  value : Generates (expression e) (typing e) (basis allowed)
  seed : Seeds e (typing e) (basis allowed)

theorem Reads.expected (h : Reads allowed e) : InContext e (typing e) (basis allowed) := h.seed.context

private theorem base (h : ScalarTerm e) : Reads allowed e := by
  constructor
  · intro q ctx
    rw [scalar_typing h]
    exact (scalar_generates h q ctx.ready).congr fun _ _ _ => Iff.rfl
  · intro q i ctx lt
    rw [scalar_typing h]
    exact (scalar_seeds h q i ctx.ready lt).congr fun _ _ _ => Iff.rfl

private theorem separate (term : Generates (expression e) (typing e) (basis allowed)) (no : isLiteral e = false)
    (eq : ∀ i, expressionCore e (some i) = expressionCore e none) : Reads allowed e := by
  refine ⟨term,?_⟩
  intro q i ctx _
  rw [eq,←expression_none]
  exact (term q ctx).congr (by simp [seeded,Basis.withType,no])

theorem Term.read (shape : Term allowed e) : Reads allowed e := by
  induction shape with
  | literal => exact base .literal
  | boolean => exact base .boolean
  | name => exact base .name
  | unary op _ inner =>
    apply separate
    · rw [unary_iff op]
      exact unary_generates inner.value _
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | binary op _ _ left right =>
    apply separate
    · rw [binary_iff op]
      exact numeric_generates op left.value right.value
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | predicate op _ _ left right =>
    apply separate
    · rw [predicate_iff op]
      exact Predicates.generates op left.value right.value left.expected right.expected
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | call use _ inputs =>
    constructor
    · intro q ctx
      rw [expression_none]
      exact procedure_core ctx use none (fun a h => (inputs a h).expected)
    · intro q i ctx _
      exact (procedure_core ctx use (some i) (fun a h => (inputs a h).expected)).congr
        (by simp [seeded,Basis.withType,basis,isLiteral])

theorem generates (shape : Term (Callable q) e) (ready : Ready q) (allocated : Allocated q) :
    Defines variableRead q (world q) (typing e q.path) (expression e none q) :=
  shape.read.value q (context ready allocated)

theorem infer_ground_iff (shape : Term (Callable q) e) (ready : Ready q) (allocated : Allocated q) (initial : FreshBody q) :
    Returns (inferValue e q) t ↔ PrincipalType (Alternatives q (world q)) (typing e q.path) q.env t :=
  (generates shape ready allocated).close_ground initial

theorem infer_ascribed_iff (shape : Term (Callable q) e) (ready : Ready q) (allocated : Allocated q)
    (initial : FreshBody q) (ordinary : Ordinary q.env ty) :
    Returns ((expectType e ty >>= readType e.site) q) t ↔
      PrincipalType (Alternatives q (world q)) (ascribed (typing e q.path) ty) q.env t :=
  (shape.read.expected.ascribed (context ready allocated) ordinary).close_ground initial

end ViveProofs.Inference.Bodies
