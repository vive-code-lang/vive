-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Generation

/-! A signature or operand type is available only when all solutions of
    the authored equations agree. The type restrictions are then applied
    to that single assignment of operand types. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification NumericRequirements

private theorem permit_demand (c : String × Constraint) :
    (demand σ c).permits env binder d ↔ c.2.permits env binder d (σ c.2.subject.2) := by
  obtain ⟨_, c⟩ := c
  cases c <;> rfl

private theorem agree_demands (cs : Checks) :
    demands σ cs = demands τ cs ↔ ∀ c ∈ cs, σ c.2.subject.2 = τ c.2.subject.2 := by
  induction cs with
  | nil => simp [demands]
  | cons c cs ih =>
    change demand σ c :: demands σ cs = demand τ c :: demands τ cs ↔ _
    simp [ih, demand]

def Permitted (q : Problem) (d : NumericDomain) (ds : List Demand) : Prop :=
  q.needs.accepts d ∧ ∀ x ∈ ds, x.permits q.env q.binder? d

theorem Same.permitted (h : Same q z) : Permitted z d ds ↔ Permitted q d ds := by
  simp [Permitted, h.needs, h.env, h.binder]

theorem uses_iff {m : Meaning} (sat : ∃ σ, m σ) :
    Uses q m cs d ↔ ∃ ds, Permitted q d ds ∧ ∀ σ, m σ → demands σ cs = ds := by
  obtain ⟨σ, hσ⟩ := sat
  constructor
  · rintro ⟨before, every⟩
    refine ⟨demands σ cs, ⟨before, ?_⟩, ?_⟩
    · intro x hit
      obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hit
      obtain ⟨ty, known, allowed⟩ := every c mem
      exact (permit_demand c).mpr ((known _ hσ).symm ▸ allowed)
    intro τ hτ
    apply (agree_demands cs).mpr
    intro c mem
    obtain ⟨ty, known, _⟩ := every c mem
    exact (known _ hτ).trans (known _ hσ).symm
  · rintro ⟨ds, ⟨before, every⟩, same⟩
    rw [← same σ hσ] at every
    refine ⟨before, fun c mem => ⟨σ c.2.subject.2, ?_, ?_⟩⟩
    · exact fun τ hτ => (agree_demands cs).mp ((same τ hτ).trans (same σ hσ).symm) c mem
    · exact (permit_demand c).mp (every _ (List.mem_map_of_mem mem))

def Accepted (r : EStateM.Result String Problem Ty) (t : Ty) (d : NumericDomain) : Prop :=
  ∃ z, r = .ok t z ∧ z.needs.accepts d

private theorem known_accepted (rep : Represents q.store m) :
    Accepted (known site v message q) t d ↔ q.needs.accepts d ∧ ∀ σ, m σ → σ v = t := by
  rw [← rep.typeOf]
  let s := {q with store := (q.store.typeOf v).2}
  change Accepted ((match (q.store.typeOf v).1 with
    | some ty => pure ty
    | _ => atSite site "S_INFERENCE" message : Solve Ty) s) t d ↔ _
  cases (q.store.typeOf v).1 with
  | none =>
    constructor
    · rintro ⟨_, h, _⟩; cases h
    · rintro ⟨_, h⟩; cases h
  | some ty =>
    change Accepted (.ok ty s) t d ↔ q.needs.accepts d ∧ some ty = some t
    simp [Accepted, s, and_comm]

/-- Close the constraints and read a recorded type with the production
    lookup. Other annotations and constant evaluation are separate. -/
def readType (site : Site) (v : Var) : Solve Ty := do
  solveConstraints
  known site v

private theorem read_type (valid : Valid q.store) (closed : q.defaults = #[])
    (norm : Normalized q.needs) (legal : Legal d) :
    Accepted (readType site v q) t d ↔
      Uses q (Model q.store) q.constraints.toList d ∧ ∀ σ, Model q.store σ → σ v = t := by
  have repr := represents_model valid
  have same : Defaults.WithHints (Model q.store) q.defaults = Model q.store := by
    funext σ
    simp [Defaults.WithHints, closed]
  have decision := solveConstraints_decides q repr (by simp [closed]) norm
  unfold Satisfies at decision
  rw [same] at decision
  change Accepted (EStateM.bind solveConstraints (fun _ => known site v) q) t d ↔ _
  unfold EStateM.bind
  cases run : solveConstraints q with
  | error e z =>
    rw [run] at decision
    constructor
    · rintro ⟨_, h, _⟩; cases h
    · exact fun ⟨uses, _⟩ => (decision _ legal ⟨repr.satisfiable, uses⟩).elim
  | ok x z =>
    rw [run] at decision
    change Accepted (known site v _ z) t d ↔ _
    rw [known_accepted decision.1.represents, decision.2 d legal]
    simp [repr.satisfiable]

/-- A source typing for the indicated inputs exists. Its result and the
    types at every required operation agree in all such typings. -/
def IsPrincipal (inputs : γ → Prop) (spec : Rule γ β) (ty : β) (ds : List Demand) : Prop :=
  (∃ g, inputs g ∧ spec g ty ds) ∧ ∀ g t us, inputs g → spec g t us → t = ty ∧ us = ds

def Alternatives (q : Problem) (ctx : Assignment → γ) : γ → Prop :=
  fun g => ∃ σ, Model q.store σ ∧ ctx σ = g

theorem Generated.principal_iff {dec : Reading α β} (e : Generated dec q ctx spec i z cs phase) :
    (∀ σ, Model z.store σ → dec.value i σ = t ∧ demands σ cs = ds) ↔
      IsPrincipal (Alternatives q ctx) spec t ds := by
  constructor
  · intro unique
    obtain ⟨σ, model⟩ := (represents_model e.state.ready.valid).satisfiable
    obtain ⟨val, req⟩ := unique σ model
    refine ⟨⟨_, ⟨σ, e.state.preserves σ model, rfl⟩, ?_⟩, ?_⟩
    · rw [← val, ← req]
      exact e.sound σ model
    rintro g u us ⟨σ, sat, rfl⟩ source
    obtain ⟨τ, model, _, val, req⟩ := e.complete σ u us sat source
    rw [← val, ← req]
    exact unique τ model
  · intro principal σ model
    exact principal.2 _ _ _ ⟨σ, e.state.preserves σ model, rfl⟩ (e.sound σ model)

/-- An independently characterized generator followed by the compiler's
    side-condition pass decides the source typing and its uniqueness. -/
theorem Defines.close {action : Solve Var} (e : Defines variableRead q ctx spec (action q))
    (empty : q.constraints = #[]) (closed : q.defaults = #[]) (norm : Normalized q.needs) (legal : Legal d) :
    Accepted ((action >>= readType site) q) ty d ↔
      ∃ ds, IsPrincipal (Alternatives q ctx) spec ty ds ∧ Permitted q d ds := by
  change Accepted (EStateM.bind action (readType site) q) ty d ↔ _
  unfold EStateM.bind
  cases run : action q with
  | error msg z =>
    rw [run] at e
    constructor
    · rintro ⟨_, eq, _⟩; cases eq
    · rintro ⟨ds, ⟨⟨_, ⟨σ, model, rfl⟩, h⟩, _⟩, _⟩
      exact (e σ ty ds model h).elim
  | ok i z =>
    rw [run] at e
    obtain ⟨cs, e⟩ := e
    have raw : z.constraints.toList = cs := by simp [e.state.checks, empty]
    have hints : z.defaults = #[] := e.state.same.defaults.trans closed
    have ok := e.state.ready.valid
    have model := (represents_model ok).satisfiable
    change Accepted (readType site i z) ty d ↔ _
    rw [read_type ok hints (e.state.same.needs.symm ▸ norm) legal, raw, uses_iff model]
    constructor
    · rintro ⟨⟨ds, allowed, req⟩, same⟩
      exact ⟨ds, e.principal_iff.mp (fun σ h => ⟨same σ h, req σ h⟩), e.state.same.permitted.mp allowed⟩
    · rintro ⟨ds, unique, allowed⟩
      have all := e.principal_iff.mpr unique
      exact ⟨⟨ds, e.state.same.permitted.mpr allowed, fun σ h => (all σ h).2⟩, fun σ h => (all σ h).1⟩

end ViveProofs.Inference
