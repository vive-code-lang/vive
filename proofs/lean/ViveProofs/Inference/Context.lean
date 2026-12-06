-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Source

/-! An expected type can be a fixed annotation or a free parameter
    shared with a caller. In the scalar fragment it adds exactly one
    equation relating that parameter to the expression result. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

theorem Defines.enter {r : Reading α β} (h : Defines r z ctx spec result phase)
    (step : Change q z [] phase) (preserved : ∀ σ, Model q.store σ → Model z.store σ) :
    Defines r q ctx spec result phase := by
  cases result with
  | error => exact fun σ t ds m => h σ t ds (preserved σ m)
  | ok x u =>
    obtain ⟨cs, old⟩ := h
    refine ⟨cs, step.then old.state, old.result, old.sound, ?_⟩
    intro σ t ds m src
    obtain ⟨τ, sat, same, facts⟩ := old.complete σ t ds (preserved σ m) src
    exact ⟨τ, sat, fun i hi => same i (Nat.lt_of_lt_of_le hi step.size), facts⟩

def Basis.withType (basis : Basis γ) (q : Problem) (i : Var) (σ : Assignment) := (basis.read q σ, σ i)

theorem Basis.captureType (basis : Basis γ) (ready : basis.supports q) (bound : i < q.store.size) :
    Captures q.store.size (basis.withType q i) :=
  fun σ τ same => Prod.ext (basis.captures ready σ τ same) (same i bound)

theorem Basis.sameType (basis : Basis γ) (same : Same q z) (i : Var) :
    basis.withType z i = basis.withType q i := by
  funext σ; simp [Basis.withType, basis.same same]

def contextAt (q : Problem) (i : Var) (σ : Assignment) := (named q σ, σ i)

theorem Ready.capturesContext (ready : Ready q) (bound : i < q.store.size) :
    Captures q.store.size (contextAt q i) :=
  lexical.captureType ready bound

theorem Same.contextAt (same : Same q z) (i : Var) : contextAt z i = contextAt q i := lexical.sameType same i

def contextual (spec : Rule γ Ty) : Rule (γ × Ty) Ty :=
  fun g ty ds => spec g.1 ty ds ∧ ty = g.2

def InContext (e : Expr) (spec : Ground γ) (basis : Basis γ := by exact lexical) :=
  ∀ q i, basis.supports q → i < q.store.size →
    Defines variableRead q (basis.withType q i) (contextual (spec q.path)) (expression e (some i) q)

/-- A literal can use its expected variable immediately. Other
    ordinary scalar nodes receive the equation after reading children. -/
def seeded (e : Expr) (spec : Rule γ Ty) : Rule (γ × Ty) Ty :=
  fun g ty ds => spec g.1 ty ds ∧ (isLiteral e → ty = g.2)

def Seeds (e : Expr) (spec : Ground γ) (basis : Basis γ := by exact lexical) :=
  ∀ q i, basis.supports q → i < q.store.size →
    Defines variableRead q (basis.withType q i) (seeded e (spec q.path)) (expressionCore e (some i) q)

def joinExpected (e : Expr) (want actual : Var) : Solve Var := do
  if let some ty ← typeOf want then
    let env := (← get).env
    if env.isOutcome ty then
      if let some t ← typeOf actual then
        unless env.isOutcome t do atSite e.site "S_RESULT" "expected an outcome constructor, local or helper call"
  unify e.site actual want
  return actual

theorem enter_value (ready : Ready q) (e : Expr) (want : Var) :
    ∃ z, Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ z = {q with store := z.store} ∧
      expression e (some want) q = (expressionCore e (some want) >>= joinExpected e want) z := by
  obtain ⟨ty, z, eq, step, model, good⟩ := typeOf_stable ready want
  refine ⟨z, step, model, by cases eq; rfl, ?_⟩
  rw [Elaboration.expression.eq_def e (some want)]
  dsimp only [Bind.bind, EStateM.bind]
  rw [eq]
  cases ty with
  | none => rfl
  | some t =>
    have no : z.env.isOutcome t = false := by rw [step.same.env]; exact (good _ rfl).2
    dsimp only [Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    simp only [no, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem finish_value (ready : Ready q) (e : Expr) (want actual : Var) :
    ∃ z, Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ z = {q with store := z.store} ∧
      joinExpected e want actual q = ((do unify e.site actual want; pure actual) : Solve Var) z := by
  obtain ⟨ty, z, eq, step, model, good⟩ := typeOf_stable ready want
  refine ⟨z, step, model, by cases eq; rfl, ?_⟩
  dsimp only [joinExpected, Bind.bind, EStateM.bind]
  rw [eq]
  cases ty with
  | none => rfl
  | some t =>
    have no : z.env.isOutcome t = false := by rw [step.same.env]; exact (good _ rfl).2
    dsimp only [Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
    simp only [no, Bool.false_eq_true, ↓reduceIte]
    rfl

def Joined := Rule.guarded equalTypes (Rule.value Prod.fst)

theorem joins (site : Site) (ready : Ready q) (hi : i < q.store.size) (hj : j < q.store.size) :
    Defines variableRead q (pairRead i j) Joined (((do unify site i j; pure i) : Solve Var) q) := by
  have eq := equate_defines (site := site) (ctx := pairRead i j) (e := .equal i j)
    (predicate := equalTypes) ready ⟨hi, hj⟩ trivial (fun _ => Iff.rfl)
  apply Defines.guarded (pair_read hi hj) eq
  intro z _ same
  exact pure_var same.ready (Nat.lt_of_lt_of_le hi same.size) (fun _ => rfl)

theorem finish_matches (ready : Ready q) (want : i < q.store.size) (actual : j < q.store.size) :
    Defines variableRead q (pairRead j i) Joined (joinExpected e i j q) := by
  obtain ⟨z, step, model, _, eq⟩ := finish_value ready e i j
  rw [eq]
  exact (joins _ step.ready (Nat.lt_of_lt_of_le actual step.size) (Nat.lt_of_lt_of_le want step.size)).enter step model

private theorem enter_then_join {basis : Basis γ} (ready : basis.supports q) (hi : i < q.store.size) (seed : Seeds e spec basis) :
    Defines variableRead q (basis.withType q i) (contextual (spec q.path))
      ((expressionCore e (some i) >>= joinExpected e i) q) := by
  let endRule : Rule ((γ × Ty) × Ty) Ty := fun g => Joined (g.2,g.1.2)
  have typed := seed q i ready hi
  have end_ (v z cs) (s : Generated variableRead q (basis.withType q i) (seeded e (spec q.path)) v z cs) :
      Defines variableRead z (extended (basis.withType q i) variableRead v) endRule (joinExpected e i v z) :=
    (finish_matches s.state.ready (Nat.lt_of_lt_of_le hi s.state.size) s.result).congr (fun _ _ _ => Iff.rfl)
  have emitted := Defines.bind (basis.captureType ready hi) typed end_
  refine emitted.congr ?_
  intro σ ty ds
  simp [Rule.then, seeded, contextual, endRule, Joined, Rule.guarded, equalTypes, Rule.value, and_assoc]
  constructor
  · rintro ⟨_, _, src, _, same, rfl, rfl⟩
    exact ⟨src, same⟩
  · rintro ⟨src, eq⟩
    exact ⟨ty, ds, src, fun _ => eq, eq, rfl, rfl⟩

theorem Seeds.context {basis : Basis γ} (seed : Seeds e spec basis) : InContext e spec basis := by
  intro q i ready hi
  obtain ⟨z, step, model, _, eq⟩ := enter_value (basis.ready ready) e i
  rw [eq]
  have emitted := enter_then_join (basis.after ready step) (Nat.lt_of_lt_of_le hi step.size) seed
  rw [basis.sameType step.same, step.same.path] at emitted
  exact emitted.enter step model

private theorem context_free (h : ScalarTerm e) (no : isLiteral e = false) (i : Var) :
    expressionCore e (some i) = expression e := by
  rw [expression_none]
  cases h <;> try contradiction
  all_goals rw [expressionCore.eq_def, expressionCore.eq_def]

theorem scalar_seeds (shape : ScalarTerm e) : Seeds e (Equations e) := by
  intro q i ready hi
  cases lit : isLiteral e with
  | false =>
    rw [context_free shape lit]
    exact (scalar_generates shape q ready).congr (by simp [seeded, contextAt, Basis.withType, lexical, lit])
  | true =>
    cases e <;> try contradiction
    rename_i token n
    rw [expressionCore]
    have noted := note_var (ctx := contextAt q i) (pick := Prod.snd) ready hi (fun _ => rfl) token.toSite
    exact noted.congr (by simp [seeded, contextAt, Basis.withType, lexical, Rule.value, lit, Equations, Rule.anchor, and_comm])

theorem scalar_context (shape : ScalarTerm e) : InContext e (Equations e) := (scalar_seeds shape).context

def ascribed (spec : Rule γ Ty) (ty : Ty) : Rule γ Ty :=
  fun g t ds => spec g t ds ∧ t = ty

def expectType (e : Expr) (ty : Ty) : Solve Var := do expression e (some (← fresh (some ty)))

theorem InContext.ascribed {basis : Basis γ} (h : InContext e spec basis) (ready : basis.supports q) (anchor : Ordinary q.env ty) :
    Defines variableRead q (basis.read q) (ascribed (spec q.path) ty) (expectType e ty q) := by
  have initial := fresh_defines (ctx := basis.read q) (want := some ty) (basis.ready ready) (by simpa using anchor)
  have use (v z cs) (given : Generated variableRead q (basis.read q) (Rule.anchor (some ty)) v z cs) :
      Defines variableRead z (extended (basis.read q) variableRead v) (contextual (spec q.path)) (expression e (some v) z) := by
    have done := h z v (basis.after ready given.state) given.result
    rw [basis.sameType given.state.same, given.state.same.path] at done
    exact done
  have emitted := Defines.bind (next := fun v => expression e (some v)) (basis.captures ready) initial use
  exact emitted.congr (by simp [Rule.then, Rule.anchor, contextual, Inference.ascribed, and_assoc, eq_comm])

/-- A closed annotation fixes the result in the source rule, including
    every operand connected to it by a chain of equalities. -/
theorem infer_ascribed_iff (shape : ScalarTerm e) (ready : Ready q) (initial : FreshBody q)
    (ordinary : Ordinary q.env ty) :
    Returns ((expectType e ty >>= readType e.site) q) t ↔
      PrincipalType (Alternatives q (named q)) (ascribed (Equations e q.path) ty) q.env t :=
  ((scalar_context shape).ascribed ready ordinary).close_ground initial

end ViveProofs.Inference
