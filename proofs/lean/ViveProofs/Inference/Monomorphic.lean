-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Closing

/-! In a monomorphic body the solver applies the declared domains directly.
    Success has a criterion over nominal types alone. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification NumericRequirements

private theorem fixed_requirement {c : Constraint} (run : c.checkType env none r ty = .ok s) : s = r := by
  cases c <;> simp [Constraint.checkType] at run <;> split at run <;> cases run <;> rfl

private theorem fixed_constraint (pure_ : q.binder? = none) (run : checkConstraint path c q = .ok x z) :
    z.binder? = none ∧ z.needs = q.needs := by
  unfold checkConstraint at run
  dsimp only at run
  cases pair : q.store.typeOf c.subject.2 with
  | mk opt s =>
    rw [pair] at run
    cases opt with
    | none => cases run
    | some t =>
      dsimp only at run
      rw [pure_] at run
      cases ty : c.checkType q.env none q.needs t with
      | error e => rw [ty] at run; cases e; cases run
      | ok req =>
        rw [ty] at run
        cases run
        exact ⟨rfl, fixed_requirement ty⟩

private theorem fixed_checks (xs : Checks) (pure_ : q.binder? = none)
    (run : (xs.foldlM (fun _ v => checkConstraint v.1 v.2) ()) q = .ok () z) : z.needs = q.needs := by
  induction xs generalizing q with
  | nil => cases run; rfl
  | cons c cs ih =>
    rw [List.foldlM_cons] at run
    change EStateM.bind (checkConstraint c.1 c.2) _ q = _ at run
    rw [EStateM.bind] at run
    cases one : checkConstraint c.1 c.2 q with
    | error e t => rw [one] at run; cases run
    | ok u t =>
      cases u
      rw [one] at run
      obtain ⟨ground, same⟩ := fixed_constraint pure_ one
      exact (ih ground run).trans same

theorem ordinary_needs (pure_ : q.binder? = none) (solved : solveConstraints q = .ok () z) :
    z.needs = q.needs := by
  unfold solveConstraints at solved
  cases hint : Defaults.solve q.store q.defaults with
  | error => rw [hint] at solved; cases solved
  | ok s =>
    rw [hint] at solved
    apply fixed_checks q.constraints.toList (q := {q with store := s}) pure_
    rw [Array.foldlM_toList]
    exact solved

private theorem known_needs (ok : known site v msg q = .ok ty z) : z.needs = q.needs := by
  let s := {q with store := (q.store.typeOf v).2}
  change (match (q.store.typeOf v).1 with
    | some ty => pure ty
    | _ => atSite site "S_INFERENCE" msg : Solve Ty) s = _ at ok
  cases hit : (q.store.typeOf v).1 with
  | none => rw [hit] at ok; cases ok
  | some value =>
    rw [hit] at ok
    have same : s = z := (EStateM.Result.ok.inj ok).2
    rw [← same]

theorem readType_needs (ground : q.binder? = none) (ok : readType site v q = .ok t z) : z.needs = q.needs := by
  change EStateM.bind solveConstraints (fun _ => known site v) q = _ at ok
  rw [EStateM.bind] at ok
  cases result : solveConstraints q with
  | error => rw [result] at ok; cases ok
  | ok x r =>
    cases x
    rw [result] at ok
    exact (known_needs ok).trans (ordinary_needs ground result)

/-- The constraint is on the declared type. The symbolic interval
    parameter is unused in the absence of a numeric binder. -/
def Demand.permitted (env : TypeEnv) (use : Demand) := ∀ d, use.permits env none d

private theorem closed_permit {use : Demand} : use.permits env none d ↔ Demand.permitted env use := by
  constructor
  · intro h other
    cases use with | mk path site kind ty => cases kind <;> exact h
  · exact fun all => all d

def PrincipalType (inputs : γ → Prop) (spec : Rule γ β) (env : TypeEnv) (ty : β) : Prop :=
  ∃ ds, IsPrincipal inputs spec ty ds ∧ ∀ use ∈ ds, Demand.permitted env use

structure FreshBody (q : Problem) : Prop where
  noBinder : q.binder? = none
  noRequirements : q.needs = {}
  noChecks : q.constraints = #[]
  noHints : q.defaults = #[]

def Returns (result : EStateM.Result String Problem α) (ty : α) :=
  ∃ z, result = .ok ty z

private theorem ordinary_success {action : Solve Var} (generated : Defines variableRead q ctx spec (action q))
    (init : FreshBody q) (legal : Legal d) :
    Accepted ((action >>= readType site) q) t d ↔ Returns ((action >>= readType site) q) t := by
  constructor
  · exact fun ⟨z, r, _⟩ => ⟨z, r⟩
  rintro ⟨z, ok⟩
  refine ⟨z, ok, ?_⟩
  change EStateM.bind action (readType site) q = _ at ok
  rw [EStateM.bind] at ok
  cases run : action q with
  | error => rw [run] at ok; cases ok
  | ok i r =>
    rw [run] at generated ok
    obtain ⟨_, g⟩ := generated
    have pure_ := g.state.same.binder.trans init.noBinder
    rw [readType_needs pure_ ok, g.state.same.needs, init.noRequirements]
    exact empty_accepts legal

theorem Defines.close_ground {action : Solve Var} (generated : Defines variableRead q ctx spec (action q))
    (init : FreshBody q) :
    Returns ((action >>= readType site) q) t ↔ PrincipalType (Alternatives q ctx) spec q.env t := by
  have legal : Legal (.interval 0 0) := by constructor <;> decide
  rw [← ordinary_success generated init legal,
    generated.close init.noChecks init.noHints (init.noRequirements.symm ▸ normalized_empty) legal]
  simp [Permitted, init.noBinder, init.noRequirements, empty_accepts legal, closed_permit, PrincipalType]

def HintsAllocated (q : Problem) := ∀ c ∈ q.defaults.toList, c.2.2.1 < q.store.size

theorem constraints_hinted (valid : Valid q.store) (pure_ : q.binder? = none)
    (unused : q.needs = {}) (allocated : HintsAllocated q) :
    let m := Defaults.WithHints (Model q.store) q.defaults
    Returns (solveConstraints q) () ↔
      (∃ σ, m σ) ∧ ∃ ds, (∀ use ∈ ds, Demand.permitted q.env use) ∧
        ∀ σ, m σ → demands σ q.constraints.toList = ds := by
  have legal : Legal (.interval 0 0) := by constructor <;> decide
  have close := solveConstraints_iff q (represents_model valid) allocated
    (unused.symm ▸ normalized_empty) legal
  have key : (∃ z, solveConstraints q = .ok () z ∧ z.needs.accepts (.interval 0 0)) ↔ Returns (solveConstraints q) () := by
    constructor
    · exact fun ⟨z, hit, _⟩ => ⟨z, hit⟩
    rintro ⟨z, hit⟩
    exact ⟨z, hit, by rw [ordinary_needs pure_ hit, unused]; exact empty_accepts legal⟩
  dsimp only
  rw [←key,close,Satisfies]
  refine and_congr_right fun sat => ?_
  rw [uses_iff sat]
  simp [Permitted,pure_,unused,empty_accepts legal,closed_permit]

private theorem constraints_iff (valid : Valid q.store) (pure_ : q.binder? = none)
    (unused : q.needs = {}) (hints : q.defaults = #[]) :
    Returns (solveConstraints q) () ↔
      ∃ ds, (∀ use ∈ ds, Demand.permitted q.env use) ∧
        ∀ σ, Model q.store σ → demands σ q.constraints.toList = ds := by
  have same : Defaults.WithHints (Model q.store) q.defaults = Model q.store := by
    funext σ; simp [Defaults.WithHints, hints]
  have sat := (represents_model valid).satisfiable
  have h := constraints_hinted valid pure_ unused (by simp [HintsAllocated,hints])
  simpa [same,sat] using h

/-- Close a generated block while retaining its control-flow result. -/
def closeResult (pass : Solve α) : Solve α := do
  let result ← pass
  solveConstraints
  return result

theorem Defines.close_result {action : Solve α} (pass : Defines (unchanged α) q ctx spec (action q) phase)
    (init : FreshBody q) :
    Returns (closeResult action q) t ↔ PrincipalType (Alternatives q ctx) spec q.env t := by
  unfold closeResult
  change Returns (EStateM.bind action _ q) _ ↔ _
  rw [EStateM.bind]
  cases run : action q with
  | error e z =>
    rw [run] at pass
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨ds, ⟨⟨_, ⟨σ, model, rfl⟩, src⟩, _⟩, _⟩
      exact (pass σ t ds model src).elim
  | ok v z =>
    rw [run] at pass
    obtain ⟨cs, made⟩ := pass
    have valid := made.state.ready.valid
    have fixed := made.state.same
    have solved := constraints_iff valid (fixed.binder.trans init.noBinder)
      (fixed.needs.trans init.noRequirements) (fixed.defaults.trans init.noHints)
    change Returns (EStateM.bind solveConstraints (fun _ => pure v) z) t ↔ _
    have read : Returns (EStateM.bind solveConstraints (fun _ => pure v) z) t ↔
        v = t ∧ Returns (solveConstraints z) () := by
      rw [EStateM.bind]
      cases solveConstraints z <;> simp [Returns, pure, EStateM.pure]
    rw [read, solved, fixed.env, made.state.checks, init.noChecks]
    constructor
    · rintro ⟨val, ds, ok, same⟩
      exact ⟨ds, made.principal_iff.mp (fun σ h => ⟨val, same σ h⟩), ok⟩
    · rintro ⟨ds, src, ok⟩
      have all := made.principal_iff.mpr src
      obtain ⟨σ, sat⟩ := (represents_model valid).satisfiable
      exact ⟨(all σ sat).1, ds, ok, fun τ h => (all τ h).2⟩

end ViveProofs.Inference
