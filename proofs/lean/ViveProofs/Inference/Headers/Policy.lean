-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Layouts
import ViveProofs.Inference.Discovery.Views

/-! A resolved parameter has an authored mode and possibly a nominal
    contract. The mode policy distinguishes descriptors, owning and
    copyable outcomes, records, scalar inputs and omitted slots. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Ownership.Signatures

def Succeeds (x : Except String α) := ∃ v, x = .ok v

private theorem fails (path site code msg) : ¬Succeeds (failAt (α := α) path site code msg) := by rintro ⟨_, e⟩; cases e
theorem succeeds_pure (x : α) : Succeeds (pure x) := ⟨x, rfl⟩
theorem fail_bind (path site code msg) (f : α → Except String β) :
    (failAt path site code msg >>= f) = failAt path site code msg := rfl

theorem denies (p : Prop) [Decidable p] (next : Except String α) (path site code msg) :
    Succeeds (if p then failAt path site code msg else next) ↔ ¬p ∧ Succeeds next := by
  split <;> simp_all [Succeeds, failAt]

theorem requires (p : Prop) [Decidable p] (next : Except String α) (path site code msg) :
    Succeeds (if p then next else failAt path site code msg) ↔ p ∧ Succeeds next := by
  split <;> simp_all [Succeeds, failAt]

def Omission (w : Work) (native : Bool) (mode : ParamMode) :=
  w.decl.isPublic = false ∧ native = false ∧
    (mode = .value ∨ (mode = .view ∧ Discovery.ViewHeader w.decl w.function))

theorem check_hole (w : Work) (env : TypeEnv) (path : String) (native : Bool) (p : ParamDecl) :
    Succeeds (w.checkParameter env path native p none) ↔ Omission w native p.mode := by
  simp only [Work.checkParameter, Omission, pure_bind, fail_bind, denies, requires, succeeds_pure,
    Bool.or_eq_true, Bool.and_eq_true, not_or, Bool.not_eq_true, beq_iff_eq, Discovery.private_header,
    and_assoc, and_true]

def Anchored (env : TypeEnv) (ty : Ty) :=
  ∃ role, env.residents[ty.spelling]? = some role ∧ role.kind = .anchored

private theorem anchored_iff (env : TypeEnv) (ty : Ty) :
    env.residents[ty.spelling]?.any (·.kind == .anchored) = true ↔ Anchored env ty := by
  unfold Anchored
  cases env.residents[ty.spelling]? with
  | none => simp
  | some role =>
    simp
    cases role.kind <;> constructor <;> intro h <;> cases h <;> rfl

def Origin (env : TypeEnv) (ty : Ty) (p : ParamDecl) := p.origin = none ∨ Anchored env ty

private def modeCheck (w : Work) (env : TypeEnv) (path : String) (native : Bool) (p : ParamDecl) (t : Ty) :=
  w.checkParameter env path native {p with origin := none} (some t)

private theorem origin_iff (w : Work) (env : TypeEnv) (path : String) (native : Bool) (p : ParamDecl) (t : Ty) :
    Succeeds (w.checkParameter env path native p (some t)) ↔ Origin env t p ∧ Succeeds (modeCheck w env path native p t) := by
  unfold modeCheck Work.checkParameter Origin
  cases e : p.origin with
  | none => simp only [true_or, true_and]
  | some parent =>
    simp only [pure_bind, fail_bind, requires, anchored_iff, reduceCtorEq, false_or]

def ValueMode (env : TypeEnv) (t : Ty) (native : Bool) (mode : ParamMode) :=
  (env.isOutcome t = true →
    native = false ∧ (if (Ownership.coreType? env t).isSome then mode = .take else mode = .value)) ∧
  (env.isRecord t = true → native = false ∧ (Ownership.coreType? env t = none → mode = .value)) ∧
  (env.isResource t = true → mode ≠ .value) ∧ (env.isScalar t = true → mode = .value)

def Mode (env : TypeEnv) (t : Ty) (native : Bool) (mode : ParamMode) : Prop :=
  match t with
  | .view .mutableBytes => True
  | .view .bytes | .view .words | .host _ => mode = ParamMode.view
  | _ => ValueMode env t native mode

private theorem mode_iff (w : Work) (env : TypeEnv) (path : String) (native : Bool) (p : ParamDecl) (t : Ty) :
    Succeeds (modeCheck w env path native p t) ↔ Mode env t native p.mode := by
  unfold modeCheck Work.checkParameter Mode
  cases t
  case' view k => cases k
  all_goals simp only [pure_bind, fail_bind, denies, requires, succeeds_pure, and_true,
    beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, ValueMode, fails, Bool.not_eq_true,
    Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
  all_goals try simp
  all_goals repeat' (split <;> simp_all [denies, requires, succeeds_pure, and_assoc])

def ParameterOK (w : Work) (env : TypeEnv) (native : Bool) (p : ParamDecl) : Prop :=
  match p.type with
  | none => Omission w native p.mode
  | some source =>
    let ty := paramType env source p.mode
    Origin env ty p ∧ Mode env ty native p.mode

theorem parameter_iff (w : Work) (env : TypeEnv) (path : String) (native : Bool) (p : ParamDecl) :
    Succeeds (w.checkParameter env path native p (sourceParameter env p).2.1) ↔ ParameterOK w env native p := by
  unfold ParameterOK sourceParameter
  cases p.type with
  | none => exact check_hole ..
  | some source =>
    change Succeeds (w.checkParameter env path native p (some (paramType env source p.mode))) ↔ _
    rw [origin_iff, mode_iff]

end ViveProofs.Inference.Headers
