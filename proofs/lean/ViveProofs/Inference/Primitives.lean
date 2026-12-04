-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Generation

/-! Primitive transitions used by the production constraint generator. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

theorem fresh_defines (ready : Ready q) (ok : ∀ ty, want = some ty → Ordinary q.env ty) :
    Defines variableRead q ctx (Rule.anchor want) (fresh want q) := by
  let pair := q.store.fresh want
  have info := (represents_model ready.valid).fresh want
  have repr := info.2.2.2
  have step := Change.replace ready repr.valid (ready.anchors.fresh ready.valid ok) info.2.1
    (fun σ h => ((repr.models σ).mp h).1)
  refine ⟨[], step, info.1, ?_, ?_⟩
  · intro σ h
    exact ⟨fun t hit => (((repr.models σ).mp h).2 t hit).symm, rfl⟩
  intro σ t _ h want
  obtain ⟨τ, model, same, val⟩ := fresh_extends ready.valid h _ t want.1
  exact ⟨τ, model, same, val, want.2.symm⟩

def OrdinaryEquation (env : TypeEnv) : Equation → Prop
  | .exact _ t => Ordinary env t
  | .equal .. => True

theorem equate_defines {e : Equation} (ready : Ready q) (bound : e.scoped q.store.size)
    (ok : OrdinaryEquation q.env e) (test : ∀ σ, predicate (ctx σ) ↔ e.holds σ) :
    Defines (unchanged Unit) q ctx (Rule.test predicate) (equate site e q) := by
  have decide := (represents_model ready.valid).solve e bound
  unfold equate
  cases run : q.store.solve e with
  | error c =>
    rw [run] at decide
    intro σ _ _ h facts
    exact decide ⟨σ, h, (test σ).mp facts.1⟩
  | ok z =>
    rw [run] at decide
    obtain ⟨size, repr⟩ := decide
    have anchors : AnchorsWithin (Ordinary q.env) z := by
      cases e with
      | exact _ ty => exact ready.anchors.exact ready.valid ok repr
      | equal _ _ => exact ready.anchors.equal ready.valid repr
    have step := Change.replace ready repr.valid anchors (Nat.le_of_eq size.symm)
      (fun σ h => ((repr.models σ).mp h).1)
    exact ⟨[], step, trivial, fun σ h => ⟨(test σ).mpr ((repr.models σ).mp h).2, rfl⟩,
      fun σ _ _ h facts => ⟨σ, (repr.models σ).mpr ⟨h, (test σ).mp facts.1⟩,
        AgreesOn.refl _ _, rfl, facts.2.symm⟩⟩

theorem requirement_defines {kind : Restriction} (ready : Ready q) (bound : i < q.store.size)
    (select : γ → Ty) (val : ∀ σ, σ i = select (ctx σ)) :
    Defines (unchanged Unit) q ctx (Rule.emit fun g => ⟨q.path, site, kind, select g⟩)
      (require (kind.test site i) q) := by
  let c := (q.path, kind.test site i)
  let z := {q with constraints := q.constraints.push c}
  have project (σ) : demand σ c = ⟨q.path, site, kind, select (ctx σ)⟩ := by
    cases kind <;> simp [demand, c, Restriction.test, restriction, Constraint.subject, val]
  have scoped_ : Scoped q.store.size [c] := by
    simp only [Scoped, List.forall_mem_singleton]
    cases kind <;> exact bound
  have step : Change q z [c] :=
    ⟨ready.after rfl (Nat.le_refl _) ready.valid ready.anchors, rfl, Nat.le_refl _, by simp [z],
      scoped_, fun _ h => h⟩
  refine ⟨[c], step, trivial, ?_, ?_⟩
  · intro σ _; simp [Rule.emit, demands, project]
  · intro σ _ _ h ds
    refine ⟨σ, h, AgreesOn.refl _ _, rfl, ?_⟩
    simpa [Rule.emit, demands, project] using ds.symm

theorem note_stable (ready : Ready q) (site : Site) (i : Var) (target : Option CallTarget) :
    ∃ z, note site i target q = .ok i z ∧ Change q z [] ∧ z.store = q.store := by
  unfold note track
  split <;> exact ⟨_, rfl, Change.quiet ready rfl rfl rfl, rfl⟩

theorem Defines.note {action : Solve Var} (h : Defines variableRead q ctx spec (action q)) (site : Site)
    (target : Option CallTarget := none) :
    Defines variableRead q ctx spec ((action >>= fun i => Elaboration.note site i target) q) := by
  change Defines _ _ _ _ (EStateM.bind _ _ q)
  unfold EStateM.bind
  cases run : action q with
  | error => rw [run] at h; exact h
  | ok i z =>
    rw [run] at h
    obtain ⟨cs, old⟩ := h
    obtain ⟨last, write, step, same⟩ := note_stable old.state.ready site i target
    change Defines _ _ _ _ (Elaboration.note site i target z)
    rw [write]
    refine ⟨cs, by simpa using old.state.then step, ?_, ?_, ?_⟩
    · rw [same]; exact old.result
    · rw [same]; exact old.sound
    · rw [same]; exact old.complete

def named (q : Problem) (σ : Assignment) (name : String) : Option Ty :=
  q.locals[name]?.bind fun l => if l.observation then none else some (σ l.var)

theorem Ready.captures (h : Ready q) : Captures q.store.size (named q) := by
  intro σ τ eq; funext name
  unfold named
  cases lookup : q.locals[name]? with
  | none => rfl
  | some loc => simp [eq _ (h.bindings _ _ lookup)]

theorem Same.named (h : Same q z) : named z = named q := by
  funext σ name
  simp [Inference.named, h.locals]

private def tracked (site : Site) (q : Problem) :=
  if site.key.1 == 0 then {q with synthetic := q.synthetic.insert site.key site} else q

private theorem track_run (site : Site) (q : Problem) : track site q = .ok () (tracked site q) := by
  unfold track tracked
  split <;> rfl

theorem track_stable (ready : Ready q) (site : Site) :
    ∃ z, track site q = .ok () z ∧ Change q z [] ∧ z.store = q.store := by
  refine ⟨tracked site q,track_run ..,?_⟩
  unfold tracked
  split <;> exact ⟨Change.quiet ready rfl rfl rfl,rfl⟩

private theorem tracked_locals (site : Site) (q : Problem) : (tracked site q).locals = q.locals := by
  unfold tracked
  split <;> rfl

theorem typeOf_stable (ready : Ready q) (i : Var) :
    ∃ ty z, typeOf i q = .ok ty z ∧ Change q z [] ∧
      (∀ σ, Model q.store σ → Model z.store σ) ∧ (∀ t, ty = some t → Ordinary q.env t) := by
  let pair := q.store.typeOf i
  have repr : Represents pair.2 (Model q.store) := (represents_model ready.valid).root i
  have size : q.store.size ≤ pair.2.size := Nat.le_of_eq (q.store.forest.find i).trace.size.symm
  exact ⟨pair.1, {q with store := pair.2}, rfl,
    Change.replace ready repr.valid (ready.anchors.of_represents ready.valid repr) size
      (fun σ => (repr.models σ).mp),
    fun σ => (repr.models σ).mpr, ready.anchors i⟩

def localRead : Reading Local Ty :=
  ⟨fun loc σ => σ loc.var, fun n l => l.var < n, fun h _ _ eq => eq _ h⟩

abbrev Names := String → Option Ty

def Rule.local (id : String) : Rule Names Ty :=
  fun env ty ds => env id = some ty ∧ ds = []

theorem lookup_defines (ready : Ready q) (name : Token) :
    Defines localRead q (named q) (Rule.local name.text) (lookup name q) := by
  change Defines _ _ _ _ (EStateM.bind (track _) _ q)
  rw [EStateM.bind, track_run]
  simp only [Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, tracked_locals]
  cases hit : q.locals[name.text]? with
  | none =>
    rintro σ _ _ _ ⟨found, _⟩
    simp [named, hit] at found
  | some loc =>
    cases obs : loc.observation with
    | true =>
      simp only [obs, ↓reduceIte]
      rintro σ _ _ _ ⟨found, _⟩
      simp [named, hit, obs] at found
    | false =>
      simp only [obs, Bool.false_eq_true, ↓reduceIte]
      let z := {(tracked name.toSite q) with
        origins := (tracked name.toSite q).origins.insert name.toSite.key loc.token
        bindings := (tracked name.toSite q).bindings.insert name.toSite.key loc.var}
      have store : z.store = q.store := by unfold z tracked; split <;> rfl
      have step : Change q z [] := by
        unfold z tracked; split <;> exact Change.quiet ready rfl rfl rfl
      have bound := ready.bindings _ _ hit
      change Defines localRead _ _ _ (.ok loc z)
      refine ⟨[], step, by simpa [localRead, store] using bound, ?_, ?_⟩
      · intro σ h
        exact ⟨by simp [named, hit, obs, localRead], rfl⟩
      rintro σ ty ds model ⟨fixed, no⟩
      exact ⟨σ, store.symm ▸ model, AgreesOn.refl _ _, by simpa [named, hit, obs, localRead] using fixed, no.symm⟩

end ViveProofs.Inference

