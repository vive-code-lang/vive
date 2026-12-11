-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Expressions
import ViveProofs.Effects.Generation.Flow

/-! A successful expression or place read composes the state changes
    of its solver actions. Type refinement and call coverage instantiate
    the same induction with independent relations on the problem. -/
namespace ViveProofs.Inference.Expressions
open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

/-- Applications and match branches may call the readers recursively. -/
class Steps (r : Problem → Problem → Prop) : Prop where
  fresh : ∀ ty, Relates r (Elaboration.fresh ty)
  typeOf : ∀ v, Relates r (Elaboration.typeOf v)
  known : ∀ s v msg, Relates r (Elaboration.known s v msg)
  combine : ∀ s a b, Relates r (Elaboration.combine s a b)
  unify : ∀ s a b, Relates r (Elaboration.unify s a b)
  defaultType : ∀ q site v ty, r q {q with defaults := q.defaults.push (q.path,site,v,ty)}
  specify : ∀ s v ty, Relates r (Elaboration.specify s v ty)
  require : ∀ c, Relates r (Elaboration.require c)
  lookup : ∀ t, Relates r (Elaboration.lookup t)
  bind : ∀ t v, Relates r (Elaboration.bind t v)
  note : ∀ s v, Relates r (Elaboration.note s v)
  noteConvert : ∀ s v, Relates r (Elaboration.note s v (some .convert))
  physical : ∀ e n code, Relates r (Elaboration.physical e n code)
  stored : ∀ e, Relates r (Elaboration.stored e)
  samePending : ∀ s p, Relates r (Elaboration.samePending s p)
  settled : ∀ s, Relates r (Elaboration.settled s)
  awaitObservation : ∀ t, Relates r (Elaboration.awaitObservation t)
  branches : ∀ {α : Type} site (arms : Array α) action,
    (∀ a, Relates r (action a)) → Relates r (Elaboration.branches site arms action)
  generate : ∀ t args expected value place_,
    (∀ a mem ctx, Relates r (value a mem ctx)) → (∀ a mem, Relates r (place_ a mem)) →
    Relates r (Calls.generate t args expected value place_)

variable {r : Problem → Problem → Prop}

private theorem reject {f : α → Solve β} : Relates r (atSite site code msg >>= f) :=
  ⟨fun bad => by cases bad⟩

private theorem error : Relates r (atSite (α := α) site code msg) :=
  ⟨fun bad => by cases bad⟩

private theorem arm {arms : Array (Token × Array Token × Token × Expr)} (v : Var)
    (arm : {x // x ∈ arms})
    (ih : ∀ result tag names marker e, (tag,names,marker,e) ∈ arms →
      Relates r (Elaboration.expression e (some result))) :
    Relates r (Elaboration.expression arm.val.2.2.2 (some v)) := by
  obtain ⟨⟨tag,names,marker,e⟩,mem⟩ := arm
  exact ih _ _ _ _ _ mem

attribute [local effect_steps] Relates.lift Relates.pure Relates.get error

attribute [local effect_steps] Steps.fresh Steps.typeOf Steps.known Steps.combine Steps.unify
  Steps.specify Steps.require Steps.lookup Steps.bind Steps.note Steps.noteConvert Steps.physical
  Steps.stored Steps.samePending Steps.settled Steps.awaitObservation

variable [Std.Refl r] [Trans r r r]

local macro "solve_step" : tactic => `(tactic|
  first
    | (intro)
    | with_reducible apply reject
    | with_reducible apply Relates.bind)

local macro "expression_steps" : tactic => `(tactic| repeat' first | solve_step | flow_step Relates.bind)

-- These queries depend only on type lookup and combination.
theorem hostPath_relates (read : ∀ v, Relates r (typeOf v))
    (e) : Relates r (hostPath e) := by
  unfold hostPath
  expression_steps

theorem matchArmAnchor_relates (read : ∀ v, Relates r (typeOf v))
    (names e) : Relates r (matchArmAnchor names e) := by
  unfold matchArmAnchor
  expression_steps

theorem matchResultAnchor_relates (read : ∀ v, Relates r (typeOf v))
    (merge : ∀ s a b, Relates r (combine s a b)) (t ty arms) :
    Relates r (matchResultAnchor t ty arms) := by
  have anchor := matchArmAnchor_relates read
  unfold matchResultAnchor
  expression_steps

variable [Steps r]

@[local effect_steps] theorem bindOutcomeFields_relates (t names v) : Relates r (bindOutcomeFields t names v) := by
  unfold bindOutcomeFields
  expression_steps

@[local effect_steps] theorem projected_relates (e expected v) : Relates r (projected e expected v) := by
  unfold projected
  expression_steps

theorem indexValue_relates (e) {value} (h : Relates r value) : Relates r (indexValue e value) := by
  unfold indexValue
  expression_steps

theorem windowBound_relates (env e) {value} (h : Relates r value) :
    Relates r (windowBound env e value) := by
  unfold windowBound
  expression_steps

private theorem readers :
    (∀ e ctx, Relates r (expression e ctx)) ∧
    (∀ e ctx, Relates r (expressionCore e ctx)) ∧
    (∀ keyword value arms expected, Relates r (matchExpr keyword value arms expected)) ∧
    (∀ e, Relates r (place e)) ∧
    (∀ env e, Relates r (plainPlace env e)) ∧
    (∀ t a b, Relates r (binaryExpr t a b)) := by
  have path := hostPath_relates (r := r) Steps.typeOf
  have anchor := matchResultAnchor_relates (r := r) Steps.typeOf Steps.combine
  apply expression.mutual_induct
    (fun e ctx => Relates r (expression e ctx))
    (fun e ctx => Relates r (expressionCore e ctx))
    (fun keyword value arms expected => Relates r (matchExpr keyword value arms expected))
    (fun e => Relates r (place e))
    (fun env e => Relates r (plainPlace env e))
    (fun t a b => Relates r (binaryExpr t a b))
  all_goals intros
  all_goals first
    | unfold Elaboration.expression
    | unfold expressionCore
    | unfold matchExpr
    | unfold place
    | unfold plainPlace
    | unfold binaryExpr
  all_goals try simp only [*, Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat' first
      | solve_step
      | with_reducible apply Steps.generate
      | with_reducible apply indexValue_relates
      | with_reducible apply windowBound_relates
      | with_reducible apply Steps.branches
      | flow_step Relates.bind
  all_goals first
    | apply Steps.defaultType (r := r)
    | exact arm _ _ (by assumption)
    | solve_by_elim only [*]

theorem expression (e ctx) : Relates r (Elaboration.expression e ctx) :=
  (readers (r := r)).1 e ctx

@[local effect_steps] theorem place (e) : Relates r (Elaboration.place e) :=
  (readers (r := r)).2.2.2.1 e

theorem capture (e) : Relates r (Elaboration.hostCapture e) := by
  have path := hostPath_relates (r := r) Steps.typeOf
  unfold Elaboration.hostCapture
  expression_steps

end ViveProofs.Inference.Expressions
