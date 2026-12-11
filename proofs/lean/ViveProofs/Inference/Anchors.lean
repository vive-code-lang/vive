-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Returns

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

private theorem addition (plus : op.text = "+") :
    Equations (.binary op (.name x) (.name y)) path names t ds ↔
      names x.text = some t ∧ names y.text = some t ∧ ds = [⟨path, op.toSite, .numeric, t⟩] := by
  simp [Equations, Ground.binary, Rule.local, binaryRule, orders, wraps, plus, and_assoc]
  constructor
  · rintro ⟨_, hx, _, hy, rfl, rfl, ds⟩; exact ⟨hx, hy, ds⟩
  · rintro ⟨hx, hy, ds⟩; exact ⟨_, hx, _, hy, rfl, rfl, ds⟩

/-- One anchored input constrains another through their sum. This
    criterion includes free inputs, aliases and conflicting nominal types. -/
theorem addition_anchored_iff (plus : op.text = "+") (ready : Ready q) (fresh : FreshBody q)
    (numeric : ∃ n, q.env.domain ty = some n)
    (left : ∀ names, Alternatives q (named q) names → names x.text = some ty) :
    Returns (inferValue (.binary op (.name x) (.name y)) q) ty ↔
      ∃ names, Alternatives q (named q) names ∧ names y.text = some ty := by
  have shape : ScalarTerm (.binary op (.name x) (.name y)) :=
    .binary (by simp [NumericOperator, plus]) .name .name
  rw [infer_ground_iff shape ready fresh]
  constructor
  · rintro ⟨ds, ⟨⟨names, model, valid⟩, _⟩, _⟩
    exact ⟨names, model, ((addition plus).mp valid).2.1⟩
  rintro ⟨names, model, rhs⟩
  refine ⟨[⟨q.path, op.toSite, .numeric, ty⟩],
    ⟨⟨names, model, (addition plus).mpr ⟨left _ model, rhs, rfl⟩⟩, ?_⟩, ?_⟩
  · intro names t ds model valid
    obtain ⟨hx, _, req⟩ := (addition plus).mp valid
    cases Option.some.inj (hx.symm.trans (left _ model))
    exact ⟨rfl, req⟩
  simp only [List.forall_mem_singleton]
  exact fun _ => numeric

private theorem literal_comparison (ordered : orders op.text) (operand : Ty) :
    Equations (.binary op (.literal s a) (.literal t b)) path names boolTy
      [⟨path, op.toSite, .numeric, operand⟩] := by
  have plain := orders_plain _ ordered
  refine ⟨operand, operand, [], [], [⟨path, op.toSite, .numeric, operand⟩], ?_, ?_, ?_, rfl⟩
  · simp [Equations, Rule.anchor]
  · simp [Equations, Rule.anchor]
  · simp [binaryRule, ordered, plain]

private theorem comparison_shape (ordered : orders op.text) :
    ScalarTerm (.binary op (.literal s a) (.literal t b)) := by
  have operator : NumericOperator op.text := by
    simp [orders] at ordered
    rcases ordered with h | h | h | h <;> simp [NumericOperator, h]
  exact .binary operator .literal .literal

private theorem distinct_operands (all : ∀ ty : Ty, [Demand.mk path site .numeric ty] = ds) : False := by
  have same := (all (.named "Left")).trans (all (.named "Right")).symm
  have eq := congrArg Demand.operand (List.cons.inj same).1
  exact (by decide : Ty.named "Left" ≠ Ty.named "Right") eq

/-- Even when the environment has exactly one numeric domain, two
    literal operands admit distinct nominal assignments before the
    comparison tests its numeric requirement. -/
theorem unanchored_comparison (ordered : orders op.text) (ready : Ready q) (fresh : FreshBody q) :
    ¬ Returns (inferValue (.binary op (.literal s a) (.literal t b)) q) ty := by
  rw [infer_ground_iff (comparison_shape ordered) ready fresh]
  rintro ⟨ds, ⟨⟨names, model, _⟩, principal⟩, _⟩
  exact distinct_operands fun u => (principal names _ _ model (literal_comparison ordered u)).2

/-- A Boolean return annotation fixes the comparison result but
    leaves its literal operands unanchored. -/
theorem unanchored_return_comparison (ordered : orders op.text) (ready : Ready q) (fresh : FreshBody q)
    (boolean : q.result = boolTy) (empty : q.pending.isEmpty) :
    ¬ Returns (closeResult (statements #[.ret site (some (.binary op (.literal s a) (.literal t b)))] top) q) true := by
  rw [return_iff (comparison_shape ordered) ready fresh (boolean.symm ▸ ready.boolean) empty, boolean]
  rintro ⟨ds, ⟨⟨names, model, _⟩, principal⟩, _⟩
  exact distinct_operands fun u => (principal names _ _ model ⟨literal_comparison ordered u, rfl⟩).2

private theorem literal_addition (plus : op.text = "+") :
    Equations (.binary op (.literal s a) (.literal t b)) path names ty ds ↔
      ds = [⟨path, op.toSite, .numeric, ty⟩] := by
  simp [Equations, Ground.binary, Rule.anchor, binaryRule, orders, wraps, plus, and_assoc]

/-- A declared numeric result fixes both operands of a sum. Constant
    evaluation subsequently checks the literal values. -/
theorem return_addition_iff (plus : op.text = "+") (ready : Ready q) (fresh : FreshBody q)
    (ordinary : Ordinary q.env q.result) (empty : q.pending.isEmpty) :
    Returns (closeResult (statements #[.ret site (some (.binary op (.literal s a) (.literal t b)))] top) q) true ↔
      ∃ d, q.env.domain q.result = some d := by
  have src : ScalarTerm (.binary op (.literal s a) (.literal t b)) :=
    .binary (by simp [NumericOperator, plus]) .literal .literal
  rw [return_iff src ready fresh ordinary empty]
  constructor
  · rintro ⟨ds, ⟨⟨_, _, h, _⟩, _⟩, permitted⟩
    rw [(literal_addition plus).mp h] at permitted
    simp only [List.forall_mem_singleton] at permitted
    exact permitted (.interval 0 0)
  intro numeric
  obtain ⟨σ, model⟩ := (represents_model ready.valid).satisfiable
  refine ⟨[⟨q.path, op.toSite, .numeric, q.result⟩],
    ⟨⟨_, ⟨σ, model, rfl⟩, (literal_addition plus).mpr rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro _ _ _ _ ⟨actual, rfl⟩
    exact ⟨rfl, (literal_addition plus).mp actual⟩
  simp only [List.forall_mem_singleton]
  exact fun _ => numeric

end ViveProofs.Inference
