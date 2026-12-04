-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Logic
import ViveProofs.Inference.Bodies.Conversions.Operators
import ViveProofs.Inference.Bodies.Conversions.Procedure
import ViveProofs.Inference.Bodies.Conversions.Close

/-! The production value reader realizes every ground
    lexical typing with arbitrary nested conversions
    and monomorphic calls. On closing, each operand
    that varies among the raw typings takes the target
    of its own conversion. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

private theorem base (h : Term heads.procedure e)
    (law : ∀ p, spec heads.target e p = plain (typing e p)) : Reads heads e := by
  have s := h.read
  constructor
  · intro q ctx
    rw [law]
    exact lift (s.value q ctx.base)
  intro q i ctx hi
  rw [law]
  exact (lift (s.expected q i ctx.base hi)).congr (by
    simp [plain,contextual,expected,Basis.withType,basis,against,and_comm,and_assoc,and_left_comm])

private theorem predicate (op : Predicates.Operator t.text) (lhs : Reads heads a) (rhs : Reads heads b) :
    Free heads (expression (.binary t a b)) (spec heads.target (.binary t a b)) := by
  rw [predicate_eq op]
  rcases op with h|h
  · rw [Predicates.rule,if_pos h]
    exact logical h lhs.checked rhs.checked
  · rw [Predicates.rule,if_neg (by simp [(Predicates.equal_plain h).1])]
    exact Free.compared h lhs.free rhs.free

theorem reads (shape : Term heads.allowed e) : Reads heads e := by
  induction shape with
  | literal =>
    apply base .literal
    intro p; funext w ⟨t,hs⟩ ds
    simp [spec,plain,typing,literal,Bodies.literal]
  | boolean =>
    apply base .boolean
    intro p; funext w ⟨t,hs⟩ ds
    simp [spec,plain,typing,boolean,Bodies.boolean,and_assoc]
  | name =>
    apply base .name
    intro p; funext w ⟨t,hs⟩ ds
    simp [spec,plain,typing,name,Bodies.name_iff]
  | unary op _ inner =>
    apply separate
    · rw [unary_eq op,unary_equation]
      exact inner.free.single (unary_action_generates _ _)
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | binary op _ _ left right =>
    apply separate
    · rw [binary_eq op,generated_pair _ _ _ op]
      exact left.free.pair right.free (numeric_pair _)
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | predicate op _ _ left right =>
    apply separate
    · exact predicate op left right
    · rfl
    · intro i; rw [expressionCore.eq_def,expressionCore.eq_def]
  | call use args inputs =>
    constructor
    · intro q ctx
      rw [expression_none]
      exact called ctx use none (fun a h => ⟨direct (args a h),inputs a h⟩)
    apply Seeds.checked
    intro q i ctx _
    exact (called ctx use (some i) (fun a h => ⟨direct (args a h),inputs a h⟩)).congr
      (by simp [given,against,isLiteral])

def targets (env : TypeEnv) (binder : Option Ty) (n : Token) : Option Ty :=
  let t := env.asType n.text
  if (env.domain t).isSome || binder == some t then some t else none

def target (q : Problem) := targets q.env q.binder?

def allowed (q : Problem) (n : Token) :=
  match target q n with
  | none => Callable q n
  | some t => Selectable q n t

def heads (q : Problem) : Heads := ⟨allowed q,target q⟩

theorem input (ready : Ready q) (allocated : Allocated q) : Input (heads q) q := by
  refine ⟨⟨ready,allocated,?_⟩,?_⟩
  · intro n ⟨a,hit⟩
    change target q n = none at hit
    simpa [heads,allowed,hit] using a
  · intro n t a hit
    change target q n = some t at hit
    simpa [heads,allowed,hit] using a

theorem generates (shape : Term (allowed q) e) (ready : Ready q) (allocated : Allocated q) :
    Describes variableRead q (world q) (spec (target q) e q.path) (expression e none q) :=
  (reads (heads := heads q) shape).free q (input ready allocated)

theorem infer_iff (shape : Term (allowed q) e) (ready : Ready q) (allocated : Allocated q) (init : FreshBody q) :
    Returns (inferValue e q) t ↔ Principal (Inference.Alternatives q (world q)) (spec (target q) e q.path) q.env t :=
  (generates shape ready allocated).close init

theorem infer_ascribed_iff (shape : Term (allowed q) e) (ready : Ready q) (allocated : Allocated q)
    (init : FreshBody q) (ordinary : Ordinary q.env ty) :
    Returns ((expectType e ty >>= readType e.site) q) t ↔
      Principal (Inference.Alternatives q (world q)) (ascribed (spec (target q) e q.path) ty) q.env t :=
  ((reads (heads := heads q) shape).checked.ascribed (input ready allocated) ordinary).close init

end ViveProofs.Inference.Bodies.Conversions
