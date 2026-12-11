-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Expressions
import ViveProofs.Inference.Models

/-! A source rule describes the result type and the ordered obligations
    on its operands, without allocating variables. The model of the
    production pass projects its solution to those observations.
    Completeness extends each source assignment over newly allocated cells. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

inductive Restriction where
  | numeric | scalar | wrapping | signed | assignable | bindable | count | fullWord
  deriving DecidableEq

def Restriction.test : Restriction → Site → Var → Constraint
  | .numeric => .numeric
  | .scalar => .scalar
  | .wrapping => .wrapping
  | .fullWord => .fullWord
  | .signed => .signed
  | .assignable => .assignable
  | .bindable => .bindable
  | .count => .count

def restriction : Constraint → Restriction
  | .numeric .. => .numeric
  | .scalar .. => .scalar
  | .wrapping .. => .wrapping
  | .fullWord .. => .fullWord
  | .signed .. => .signed
  | .assignable .. => .assignable
  | .bindable .. => .bindable
  | .count .. => .count

structure Demand where
  path : String
  site : Site
  kind : Restriction
  operand : Ty

def Demand.permits (d : Demand) (env : TypeEnv) (binder : Option Ty) (interval : NumericDomain) :=
  (d.kind.test d.site 0).permits env binder interval d.operand

abbrev Checks := List (String × Constraint)

def demand (σ : Assignment) (item : String × Constraint) : Demand :=
  ⟨item.1, item.2.subject.1, restriction item.2, σ item.2.subject.2⟩

def demands (σ : Assignment) (cs : Checks) := cs.map (demand σ)

def Scoped (n : Nat) (cs : Checks) := ∀ c ∈ cs, c.2.subject.2 < n

theorem Scoped.agrees (h : Scoped n cs) (same : AgreesOn n σ τ) : demands τ cs = demands σ cs :=
  List.map_congr_left fun item hit => by simp [demand, same _ (h item hit)]

/-- Ordinary input anchors are named types that never trigger contextual
    result selection. Numeric and Boolean operations can then be described
    independently of the order in which the solver sees their operands. -/
def Ordinary (env : TypeEnv) (t : Ty) : Prop :=
  (∃ n, t = .named n) ∧ env.isOutcome t = false

structure Ready (q : Problem) : Prop where
  valid : Valid q.store
  boolean : Ordinary q.env boolTy
  anchors : AnchorsWithin (Ordinary q.env) q.store
  bindings : ∀ (name : String) (l : Local), q.locals[name]? = some l → l.var < q.store.size

inductive ScopeLevel where
  | expression | block

inductive Phase where
  | within (level : ScopeLevel) | group

abbrev Phase.expression := Phase.within .expression
abbrev Phase.block := Phase.within .block

def obligations (phase : Phase) (pending : Std.HashSet String) : Std.HashSet String :=
  if phase matches .within .expression then pending else if pending.isEmpty then {} else pending

private theorem obligations_empty (phase : Phase) (p : Std.HashSet String) : (obligations phase p).isEmpty = p.isEmpty := by
  cases phase with
  | group => by_cases h : p.isEmpty <;> simp [obligations,h]
  | within level => cases level <;> by_cases h : p.isEmpty <;> simp [obligations,h]

private theorem obligations_group (phase : Phase) (p : Std.HashSet String) :
    obligations .group (obligations phase p) = obligations .group p := by
  change (if (obligations phase p).isEmpty then {} else obligations phase p) = if p.isEmpty then {} else p
  rw [obligations_empty]
  by_cases h : p.isEmpty <;> simp [obligations,h]

/-- All phases preserve the declaration environment. A block can
    extend its lexical context. Starting a procedure selects a new
    source file, header, result and body. -/
def background (q : Problem) (phase := Phase.expression) : Problem :=
  {q with
    path := if phase matches .within _ then q.path else "",
    functionName := if phase matches .within _ then q.functionName else "",
    heads := if phase matches .within _ then q.heads else {},
    result := if phase matches .within _ then q.result else boolTy,
    task := if phase matches .within _ then q.task else false,
    locals := if phase matches .within .expression then q.locals else {},
    scope := if phase matches .within .expression then q.scope else {},
    inside := if phase matches .within .expression then q.inside else 0,
    pending := obligations phase q.pending,
    store := {}, constraints := #[], exprs := {}, bindings := {}, origins := {},
    synthetic := {}, stored := {}, calls := {}}

def Same (q z : Problem) (phase := Phase.expression) := background z phase = background q phase

private theorem Same.project (h : Same q z phase) (f : Problem → α) :
    f (background z phase) = f (background q phase) := congrArg f h

theorem Same.env (h : Same q z phase) : z.env = q.env := h.project Problem.env
theorem Same.path (h : Same q z (.within level)) : z.path = q.path := h.project Problem.path
theorem Same.signatures (h : Same q z phase) : z.signatures = q.signatures := h.project Problem.signatures
theorem Same.templates (h : Same q z phase) : z.templates = q.templates := h.project Problem.templates
theorem Same.requests (h : Same q z phase) : z.templateCalls = q.templateCalls := h.project Problem.templateCalls
theorem Same.defaults (h : Same q z phase) : z.defaults = q.defaults := h.project Problem.defaults
theorem Same.needs (h : Same q z phase) : z.needs = q.needs := h.project Problem.needs
theorem Same.binder (h : Same q z phase) : z.binder? = q.binder? := h.project Problem.binder?
theorem Same.pending (h : Same q z) : z.pending = q.pending := h.project Problem.pending
theorem Same.obligations (h : Same q z phase) : Inference.obligations phase z.pending = Inference.obligations phase q.pending :=
  h.project Problem.pending
theorem Same.settled (h : Same q z phase) : z.pending.isEmpty = q.pending.isEmpty := by
  simpa only [obligations_empty] using congrArg Std.HashSet.isEmpty h.obligations
theorem Same.result (h : Same q z (.within level)) : z.result = q.result := h.project Problem.result
theorem Same.scope (h : Same q z) : z.scope = q.scope := h.project Problem.scope
theorem Same.locals (h : Same q z) : z.locals = q.locals := h.project Problem.locals
theorem Same.inside (h : Same q z) : z.inside = q.inside := h.project Problem.inside

theorem Same.block (h : Same q z) : Same q z .block := by
  have eq := h.project (fun p => background p .block)
  exact eq

theorem Same.group (h : Same q z phase) : Same q z .group := by
  have collapse (x : Problem) : background (background x phase) .group = background x .group := by
    unfold background
    simp only [obligations_group]
    rfl
  exact (collapse z).symm.trans ((h.project (fun p => background p .group)).trans (collapse q))

theorem Ready.after (ready : Ready q) (same : Same q z) (size : q.store.size ≤ z.store.size)
    (valid : Valid z.store) (anchors : AnchorsWithin (Ordinary q.env) z.store) : Ready z :=
  ⟨valid, same.env.symm ▸ ready.boolean, same.env.symm ▸ anchors, fun n l h =>
    Nat.lt_of_lt_of_le (ready.bindings n l (same.locals ▸ h)) size⟩

structure Change (q z : Problem) (cs : Checks) (phase := Phase.expression) : Prop where
  ready : Ready z
  same : Same q z phase
  size : q.store.size ≤ z.store.size
  checks : z.constraints.toList = q.constraints.toList ++ cs
  bounded : Scoped z.store.size cs
  preserves : ∀ σ, Model z.store σ → Model q.store σ

theorem Change.block (h : Change q z cs) : Change q z cs .block :=
  ⟨h.ready,h.same.block,h.size,h.checks,h.bounded,h.preserves⟩

theorem Change.group (h : Change q z cs phase) : Change q z cs .group :=
  ⟨h.ready,h.same.group,h.size,h.checks,h.bounded,h.preserves⟩

theorem Change.then (a : Change q z xs phase) (b : Change z r ys phase) : Change q r (xs ++ ys) phase := by
  refine ⟨b.ready, Eq.trans b.same a.same, Nat.le_trans a.size b.size, ?_, ?_,
    fun σ h => a.preserves σ (b.preserves σ h)⟩
  · rw [b.checks, a.checks, List.append_assoc]
  intro item hit
  rcases List.mem_append.mp hit with old | fresh
  · exact Nat.lt_of_lt_of_le (a.bounded item old) b.size
  · exact b.bounded item fresh

def Captures (n : Nat) (ctx : Assignment → γ) := ∀ σ τ, AgreesOn n σ τ → ctx τ = ctx σ

structure Reading (α β : Type) where
  value : α → Assignment → β
  bounded : Nat → α → Prop
  captures : bounded n x → Captures n (value x)

def variableRead : Reading Var Ty :=
  ⟨fun i σ => σ i, fun n i => i < n, fun bound _ _ agree => agree _ bound⟩

def unchanged (α : Type) : Reading α α := ⟨fun x _ => x, fun _ _ => True, fun _ _ _ _ => rfl⟩

/-- A relation on ground inputs, a result and its source obligations. -/
abbrev Rule (γ β : Type) := γ → β → List Demand → Prop

def Rule.then (first : Rule γ α) (after : Rule (γ × α) β) : Rule γ β :=
  fun Γ b ds => ∃ a xs ys, first Γ a xs ∧ after (Γ,a) b ys ∧ ds = xs ++ ys

structure Generated (read : Reading α β) (q : Problem) (ctx : Assignment → γ) (spec : Rule γ β)
    (v : α) (z : Problem) (cs : Checks) (phase := Phase.expression) : Prop where
  state : Change q z cs phase
  result : read.bounded z.store.size v
  sound : ∀ σ, Model z.store σ → spec (ctx σ) (read.value v σ) (demands σ cs)
  complete : ∀ σ t ds, Model q.store σ → spec (ctx σ) t ds →
    ∃ τ, Model z.store τ ∧ AgreesOn q.store.size σ τ ∧ read.value v τ = t ∧ demands τ cs = ds

def Defines (read : Reading α β) (q : Problem) (ctx : Assignment → γ) (spec : Rule γ β)
    (result : EStateM.Result String Problem α) (phase := Phase.expression) : Prop :=
  match result with
  | .error .. => ∀ σ t ds, Model q.store σ → ¬spec (ctx σ) t ds
  | .ok v z => ∃ cs, Generated read q ctx spec v z cs phase

theorem Defines.block {read : Reading α β} (h : Defines read q ctx spec result) : Defines read q ctx spec result .block := by
  cases result with
  | error => exact h
  | ok =>
    obtain ⟨cs,w⟩ := h
    exact ⟨cs,w.state.block,w.result,w.sound,w.complete⟩

theorem Defines.group {read : Reading α β} (h : Defines read q ctx spec result phase) :
    Defines read q ctx spec result .group := by
  cases result with
  | error => exact h
  | ok =>
    obtain ⟨cs,w⟩ := h
    exact ⟨cs,w.state.group,w.result,w.sound,w.complete⟩

def extended (ctx : Assignment → γ) (read : Reading α β) (x : α) (σ : Assignment) :=
  (ctx σ, read.value x σ)

theorem Generated.captures {read : Reading α β} (written : Generated read q ctx spec x z cs phase) (scope : Captures q.store.size ctx) :
    Captures z.store.size (extended ctx read x) := by
  intro σ τ same
  exact Prod.ext (scope _ _ (fun i hi => same i (Nat.lt_of_lt_of_le hi written.state.size)))
    (read.captures written.result _ _ same)

/-- Both directions compose. The second stage observes the incoming
    assignment and the result of the first. Its constraints follow all
    the constraints the first stage emitted. -/
theorem Defines.bind_run {action : Solve α} {next : α → Solve β} (scope : Captures q.store.size ctx)
    (one : Defines left q ctx first (action q) phase)
    (two : ∀ x z xs, action q = .ok x z → Generated left q ctx first x z xs phase →
      Defines right z (extended ctx left x) after (next x z) phase) :
    Defines right q ctx (first.then after) ((action >>= next) q) phase := by
  change Defines _ _ _ _ (EStateM.bind action next q) phase
  unfold EStateM.bind
  cases h : action q with
  | error e z =>
    rw [h] at one
    rintro σ t ds model ⟨x, ps, _, h₁, _⟩
    exact one σ x ps model h₁
  | ok x z =>
    rw [h] at one
    obtain ⟨xs, a⟩ := one
    have b := two x z xs h a
    change Defines _ _ _ _ (next x z) phase
    cases h : next x z with
    | error e r =>
      rw [h] at b
      rintro σ t ds model ⟨u, ps, qs, h₁, h₂, _⟩
      obtain ⟨τ, sat, agree, value, _⟩ := a.complete σ u ps model h₁
      exact b τ t qs sat (by simpa [extended, scope _ _ agree, value] using h₂)
    | ok y r =>
      rw [h] at b
      obtain ⟨ys, b⟩ := b
      refine ⟨xs ++ ys, a.state.then b.state, b.result, ?_, ?_⟩
      · intro σ model
        exact ⟨_, _, _, a.sound σ (b.state.preserves σ model), b.sound σ model, List.map_append⟩
      rintro σ t ds model ⟨u, ps, qs, h₁, h₂, rfl⟩
      obtain ⟨τ, sat, agree, value, firstUses⟩ := a.complete σ u ps model h₁
      obtain ⟨ρ, sat', agree', value', secondUses⟩ := b.complete τ t qs sat
        (by simpa [extended, scope _ _ agree, value] using h₂)
      refine ⟨ρ, sat', agree.then a.state.size agree', value', ?_⟩
      show demands ρ (xs ++ ys) = ps ++ qs
      have joined : demands ρ (xs ++ ys) = demands ρ xs ++ demands ρ ys := List.map_append
      rw [joined, a.state.bounded.agrees agree', firstUses, secondUses]

theorem Defines.bind {action : Solve α} {next : α → Solve β} (scope : Captures q.store.size ctx)
    (one : Defines left q ctx first (action q) phase)
    (two : ∀ x z xs, Generated left q ctx first x z xs phase →
      Defines right z (extended ctx left x) after (next x z) phase) :
    Defines right q ctx (first.then after) ((action >>= next) q) phase :=
  Defines.bind_run scope one (fun x z xs _ => two x z xs)

/-- Change the presentation of the ground relation or the values it captures. -/
theorem Defines.congr_model {decoder : Reading α β} (h : Defines decoder q ctx spec result phase)
    (eqv : ∀ σ, Model q.store σ → ∀ t ds, spec (ctx σ) t ds ↔ spec' (ctx' σ) t ds) :
    Defines decoder q ctx' spec' result phase := by
  cases result with
  | error => exact fun σ t ds m h' => h σ t ds m ((eqv σ m t ds).mpr h')
  | ok v z =>
    obtain ⟨cs, old⟩ := h
    exact ⟨cs, old.state, old.result, fun σ m => (eqv σ (old.state.preserves σ m) _ _).mp (old.sound σ m),
      fun σ t ds m h' => old.complete σ t ds m ((eqv σ m _ _).mpr h')⟩

theorem Defines.congr {decoder : Reading α β} (h : Defines decoder q ctx spec result phase)
    (eqv : ∀ σ t ds, spec (ctx σ) t ds ↔ spec' (ctx' σ) t ds) :
    Defines decoder q ctx' spec' result phase := h.congr_model (fun σ _ => eqv σ)

def Rule.value (pick : γ → β) : Rule γ β :=
  fun ctx v ds => v = pick ctx ∧ ds = []

def Rule.anchor (ty : Option Ty) : Rule γ Ty :=
  fun _ v ds => (∀ t, ty = some t → t = v) ∧ ds = []

def Rule.test (predicate : γ → Prop) : Rule γ Unit :=
  fun ctx _ ds => predicate ctx ∧ ds = []

def Rule.emit (request : γ → Demand) : Rule γ Unit :=
  fun ctx _ ds => ds = [request ctx]

theorem Change.replace (ready : Ready q) (valid : Valid store)
    (anchors : AnchorsWithin (Ordinary q.env) store)
    (size : q.store.size ≤ store.size) (prev : ∀ σ, Model store σ → Model q.store σ) :
    Change q {q with store} [] :=
  ⟨ready.after rfl size valid anchors, rfl, size, by simp, by simp [Scoped], prev⟩

theorem Change.quiet (ready : Ready q) (same : Same q z) (store : z.store = q.store)
    (checks : z.constraints = q.constraints) : Change q z [] := by
  have size : q.store.size ≤ z.store.size := by simp [store]
  exact ⟨ready.after same size (store.symm ▸ ready.valid) (store.symm ▸ ready.anchors),
    same, size, by simp [checks], by simp [Scoped], fun σ h => store ▸ h⟩

theorem defines_value {decoder : Reading α β} (h : Change q z [] phase)
    (preserved : ∀ σ, Model q.store σ → Model z.store σ)
    (bound : decoder.bounded z.store.size x) (val : ∀ σ, decoder.value x σ = select (ctx σ)) :
    Defines decoder q ctx (Rule.value select) (.ok x z) phase :=
  ⟨[], h, bound, fun σ _ => ⟨val σ, rfl⟩, fun σ _ _ sat ⟨want, no⟩ =>
    ⟨σ, preserved σ sat, AgreesOn.refl _ _, (val σ).trans want.symm, no.symm⟩⟩

end ViveProofs.Inference

