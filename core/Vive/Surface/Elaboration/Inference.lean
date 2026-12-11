-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.DefaultsProof
import Vive.Surface.Elaboration.NumericProof
import Vive.Surface.Elaboration.Calls

/-! Rules for Surface constraints. An operation needs a unique nominal
    identity from its equations. A numeric parameter stands for an arbitrary
    legal interval until each use has been checked. -/
namespace Vive.Surface.Elaboration

open NumericRequirements Unification

def Constraint.permits (c : Constraint) (env : TypeEnv) (binder : Option Ty)
    (d : NumericDomain) (ty : Ty) : Prop :=
  let domain := if binder = some ty then some d else env.domain ty
  match c with
  | .numeric .. => ∃ x, domain = some x
  | .scalar .. => ty = .named "Bool" ∨ ∃ x, domain = some x
  | .wrapping .. => ∃ x, domain = some x ∧ x.allowsWrapping
  | .fullWord .. => ∃ x, domain = some x ∧ x.lower = 0 ∧ x.upper = 2^64-1
  | .signed .. => ∃ x, domain = some x ∧ x.lower < 0
  | .count .. => ∃ x, domain = some x ∧ x.lower = 0 ∧ x.upper ≤ 2^64-1
  | .bindable .. | .assignable .. => Storable ty

private def accepted (d : NumericDomain) (check : Except (String × String) NumericRequirements) :=
  ∃ r, check = .ok r ∧ r.accepts d

private theorem accepted_ok (d) (r : NumericRequirements) : accepted d (.ok r) ↔ r.accepts d := by
  simp [accepted]

private theorem accepted_if (test : Prop) [Decidable test] (d) (r : NumericRequirements) (error) :
    accepted d (if test then .ok r else .error error) ↔ r.accepts d ∧ test := by
  by_cases h : test <;> simp [accepted,h]

theorem checkType_exact (c : Constraint) (env : TypeEnv) (binder : Option Ty)
    (r : NumericRequirements) (ty : Ty) (legal : Legal d) :
    (∃ t, c.checkType env binder r ty = .ok t ∧ t.accepts d) ↔
    r.accepts d ∧ c.permits env binder d ty := by
  change accepted d _ ↔ _
  have word : Int.ofNat (UInt64.size-1) = 2^64-1 := rfl
  have upper : d.upper ≤ 2^64-1 := legal.maximum
  cases c with
  | assignable | bindable => cases ty <;> simp [Constraint.permits,Storable,Constraint.checkType,accepted]
  | numeric | scalar | signed | wrapping | fullWord | count =>
    by_cases hs : binder = some ty
    · simp [Constraint.checkType,Constraint.permits,hs,accepted_ok,
        signed_iff,zeroBased_iff,wrapping_iff,fullWord_iff r legal,upper] <;> exact fun _ _ => upper
    · cases he : env.domain ty <;>
        simp [Constraint.checkType,Constraint.permits,TypeEnv.isScalar,beq_iff_eq,hs,he,accepted_if,accepted_ok,word] <;> simp [accepted]

private theorem normalized_check {c : Constraint} (ok : c.checkType env b r ty = .ok u)
    (h : Normalized r) : Normalized u := by
  cases c <;> simp only [Constraint.checkType] at ok <;>
    split at ok <;> (try split at ok) <;> cases ok <;>
    first | exact h | exact h.signed | exact h.wrapping | exact normalized_zeroBased r | exact normalized_fullWord r

/-- Side conditions test a type determined by the equations. A restriction
    alone cannot invent a nominal type. -/
def Use (q : Problem) (facts : Meaning) (c : Constraint) (d : NumericDomain) :=
  ∃ ty, (∀ σ, facts σ → σ c.subject.2 = ty) ∧ c.permits q.env q.binder? d ty

structure ResultFacts (q z : Problem) (facts : Meaning) : Prop where
  env : z.env = q.env
  binder : z.binder? = q.binder?
  size : z.store.size = q.store.size
  represents : Represents z.store facts
  normalized : Normalized z.needs

def Decision (q : Problem) (facts : Meaning) (models : NumericDomain → Prop) :
    EStateM.Result String Problem Unit → Prop
  | .ok _ z => ResultFacts q z facts ∧ ∀ d, Legal d → (z.needs.accepts d ↔ models d)
  | .error _ _ => ∀ d, Legal d → ¬models d

private theorem lookup_info (h : Represents s p) (v : Var) :
    (s.typeOf v).2.size = s.size ∧ Represents (s.typeOf v).2 p :=
  ⟨(s.forest.find v).trace.size,h.root v⟩

private theorem use_exact (q : Problem) (c : Constraint) (h : Represents q.store facts)
    (e : (q.store.typeOf c.subject.2).1 = some ty) (d : NumericDomain) :
    Use q facts c d ↔ c.permits q.env q.binder? d ty := by
  unfold Use
  simp only [← h.typeOf, e,Option.some.injEq]
  simp

theorem checkConstraint_decides (path : String) (c : Constraint) (q : Problem)
    (h : Represents q.store facts) (norm : Normalized q.needs) :
    Decision q facts (fun d => q.needs.accepts d ∧ Use q facts c d) (checkConstraint path c q) := by
  have info := lookup_info h c.subject.2
  unfold checkConstraint
  dsimp only
  cases e : q.store.typeOf c.subject.2 with
  | mk t s =>
    rw [e] at info
    cases t with
    | none =>
      intro d _ assumptions
      obtain ⟨ty,u,_⟩ := assumptions.2
      have bad := (h.typeOf _ _).mpr u
      rw [e] at bad
      cases bad
    | some ty =>
      have ok : (q.store.typeOf c.subject.2).1 = some ty := by rw [e]
      dsimp only
      cases check : c.checkType q.env q.binder? q.needs ty with
      | error why =>
        cases why
        intro d legal assumed
        have possible := (checkType_exact c q.env q.binder? q.needs ty legal).mpr
          ⟨assumed.1,(use_exact q c h ok d).mp assumed.2⟩
        simp [check] at possible
      | ok needs =>
        refine ⟨⟨rfl,rfl,info.1,info.2,normalized_check check norm⟩,?_⟩
        intro d legal
        have exact_ := checkType_exact c q.env q.binder? q.needs ty legal
        simpa [check,use_exact q c h ok d] using exact_

def Uses (q : Problem) (facts : Meaning) (uses : List (String × Constraint)) (d : NumericDomain) :=
  q.needs.accepts d ∧ ∀ item ∈ uses, Use q facts item.2 d

private theorem step_rest (h : ResultFacts q z facts)
    (step : z.needs.accepts d ↔ q.needs.accepts d ∧ Use q facts c d) :
    Uses z facts rest d ↔ Uses q facts ((path,c)::rest) d := by
  simp [Uses,step,Use,h.env,h.binder,and_assoc]

private theorem ResultFacts.trans (first : ResultFacts q z facts) (next : ResultFacts z t facts) :
    ResultFacts q t facts :=
  ⟨next.env.trans first.env,next.binder.trans first.binder,next.size.trans first.size,
    next.represents,next.normalized⟩

private def each (_ : Unit) (item : String × Constraint) := checkConstraint item.1 item.2

private theorem uses_decide (q : Problem) (cs : List (String × Constraint)) (h : Represents q.store facts)
    (norm : Normalized q.needs) : Decision q facts (Uses q facts cs) (cs.foldlM each () q) := by
  induction cs generalizing q with
  | nil => exact ⟨⟨rfl,rfl,rfl,h,norm⟩,by simp [Uses]⟩
  | cons el rest ih =>
    obtain ⟨path,c⟩ := el
    have check := checkConstraint_decides path c q h norm
    rw [List.foldlM_cons]
    change Decision _ _ _ (EStateM.bind (checkConstraint path c) (fun v => rest.foldlM each v) q)
    unfold EStateM.bind
    cases result : checkConstraint path c q with
    | error msg z =>
      rw [result] at check
      intro d legal use
      exact check d legal ⟨use.1,use.2 (path,c) (by simp)⟩
    | ok value z =>
      cases value
      rw [result] at check
      obtain ⟨info,eq⟩ := check
      have tail := ih z info.represents info.normalized
      change Decision _ _ _ (rest.foldlM each () z)
      cases result : rest.foldlM each () z with
      | error msg t =>
        rw [result] at tail
        exact fun d legal h => tail d legal ((step_rest info (eq d legal)).mpr h)
      | ok _ t =>
        rw [result] at tail
        exact ⟨info.trans tail.1,fun d legal => (tail.2 d legal).trans (step_rest info (eq d legal))⟩

theorem checkUses_decides (q : Problem) (h : Represents q.store facts) (norm : Normalized q.needs)
    (cs : Array (String × Constraint)) : Decision q facts (Uses q facts cs.toList) (checkUses cs q) := by
  have checked := uses_decide q cs.toList h norm
  rw [Array.foldlM_toList] at checked
  exact checked

/-- Admission of an arbitrary finite array of actual Surface side constraints.
    Every successful open result denotes precisely the allowed intervals. -/
theorem Decision.exact (exact_ : Decision q facts goal out) (legal : Legal d) :
    (∃ z, out = .ok () z ∧ z.needs.accepts d) ↔ goal d := by
  cases result : out with
  | error e z =>
    rw [result] at exact_
    simp [exact_ d legal]
  | ok x z =>
    cases x
    rw [result] at exact_
    simpa using exact_.2 d legal

theorem Decision.possible (exact_ : Decision q facts goal out) :
    (∃ z, out = .ok () z ∧ z.needs.possible) ↔ ∃ d, Legal d ∧ goal d := by
  cases result : out with
  | error e z =>
    rw [result] at exact_
    constructor
    · rintro ⟨_,err,_⟩; cases err
    · rintro ⟨d,l,u⟩; exact (exact_ d l u).elim
  | ok x z =>
    cases x
    rw [result] at exact_
    have equivalence := possible_iff exact_.1.normalized
    simp only [EStateM.Result.ok.injEq,true_and,exists_eq_left']
    rw [equivalence]
    exact exists_congr fun d => and_congr_right (exact_.2 d)

/-- Declarative criterion at the point the solver closes a body or scheme.
    The hints must have at least one model. Every use must have a unique type
    among all of those models, and this interval must support that operation. -/
def Satisfies (q : Problem) (prior : Meaning) (d : NumericDomain) : Prop :=
  (∃ σ, Defaults.WithHints prior q.defaults σ) ∧
  Uses q (Defaults.WithHints prior q.defaults) q.constraints.toList d

theorem solveConstraints_decides (q : Problem) (h : Represents q.store prior)
    (scope : ∀ c ∈ q.defaults.toList, c.2.2.1 < q.store.size) (norm : Normalized q.needs) :
    Decision q (Defaults.WithHints prior q.defaults) (Satisfies q prior) (solveConstraints q) := by
  have defaulted := Defaults.solve_correct h q.defaults scope
  unfold solveConstraints
  cases eq : Defaults.solve q.store q.defaults with
  | error msg =>
    rw [eq] at defaulted
    exact fun _ _ sat => defaulted sat.1
  | ok store =>
    rw [eq] at defaulted
    let state := {q with store}
    have result := checkUses_decides state defaulted.2 norm q.constraints
    let prev : ResultFacts q state (Defaults.WithHints prior q.defaults) :=
      ⟨rfl,rfl,defaulted.1,defaulted.2,norm⟩
    change Decision _ _ _ (checkUses _ state)
    cases checked : checkUses q.constraints state with
    | error msg z =>
      rw [checked] at result
      exact fun d legal sat => result d legal sat.2
    | ok _ z =>
      rw [checked] at result
      refine ⟨prev.trans result.1, fun d legal => ?_⟩
      rw [result.2 d legal]
      exact ⟨fun ok => ⟨defaulted.2.satisfiable,ok⟩,And.right⟩

theorem solveConstraints_iff (q : Problem) (h : Represents q.store prior)
    (scope : ∀ c ∈ q.defaults.toList, c.2.2.1 < q.store.size) (norm : Normalized q.needs)
    (legal : Legal d) :
    (∃ z, solveConstraints q = .ok () z ∧ z.needs.accepts d) ↔ Satisfies q prior d :=
  (solveConstraints_decides q h scope norm).exact legal

theorem solveConstraints_possible (q : Problem) (h : Represents q.store prior)
    (scope : ∀ c ∈ q.defaults.toList, c.2.2.1 < q.store.size) (norm : Normalized q.needs) :
    (∃ z, solveConstraints q = .ok () z ∧ z.needs.possible) ↔ ∃ d, Legal d ∧ Satisfies q prior d :=
  (solveConstraints_decides q h scope norm).possible

/-- The state adapters used by expression inference. Only the located error
    text differs from the underlying unifier. -/
def storeResult : EStateM.Result String Problem Unit → Except String Store
  | .ok _ q => .ok q.store
  | .error message _ => .error message

theorem equate_decides (q : Problem) (h : Represents q.store prior)
    (site : Site) (e : Equation) (scope : e.scoped q.store.size) :
    Decides q.store.size (fun σ => prior σ ∧ e.holds σ) (storeResult (equate site e q)) := by
  have decision := h.solve e scope
  unfold equate
  cases res : q.store.solve e with
  | ok s => rw [res] at decision; exact decision
  | error clash =>
    rw [res] at decision
    cases clash
    exact decision

theorem fresh_spec (q : Problem) (h : Represents q.store prior) (ty : Option Ty) :
    ∃ i z, fresh ty q = .ok i z ∧ i < z.store.size ∧ q.store.size ≤ z.store.size ∧
      (ty = none → i = q.store.size) ∧ Represents z.store (fun σ => prior σ ∧ annotates ty i σ) := by
  have step := h.fresh ty
  let result := q.store.fresh ty
  exact ⟨result.1,{q with store := result.2},rfl,step⟩

theorem known_iff (q : Problem) (h : Represents q.store prior) (site : Site) (i : Var) (t : Ty)
    (message : String) :
    (∃ next, known site i message q = .ok t next) ↔ ∀ σ, prior σ → σ i = t := by
  rw [← h.typeOf]
  let s := {q with store := (q.store.typeOf i).2}
  change (∃ next, (match (q.store.typeOf i).1 with
    | some ty => pure ty
    | _ => atSite site "S_INFERENCE" message : Solve Ty) s = .ok t next) ↔ _
  cases (q.store.typeOf i).1 with
  | none => exact ⟨(fun ⟨_,e⟩ => nomatch e), (fun e => nomatch e)⟩
  | some ty => change (∃ next, EStateM.Result.ok ty s = .ok t next) ↔ some ty = some t; simp

/-- Joint completeness for exact annotations, type equalities, conversion
    hints and side conditions. The equation engine is the one called by
    both 'unify' and 'specify'. The final phase is 'solveConstraints'. -/
theorem inference_iff (q : Problem) (h : Represents q.store prior) (es : List Equation)
    (scope : ∀ e ∈ es, e.scoped q.store.size)
    (hints : ∀ c ∈ q.defaults.toList, c.2.2.1 < q.store.size)
    (norm : Normalized q.needs) (legal : Legal d) :
    (∃ s z, es.foldlM Store.solve q.store = .ok s ∧
      solveConstraints {q with store := s} = .ok () z ∧ z.needs.accepts d) ↔
    Satisfies q (fun σ => prior σ ∧ ∀ e ∈ es, e.holds σ) d := by
  have dec := h.equations es scope
  cases out : es.foldlM Store.solve q.store with
  | error clash =>
    rw [out] at dec
    constructor
    · rintro ⟨_,_,eq,_⟩; cases eq
    · intro sat
      obtain ⟨σ,eq,_⟩ := sat.1
      exact (dec ⟨σ,eq⟩).elim
  | ok t =>
    rw [out] at dec
    have valid (c : Conversion) (member : c ∈ q.defaults.toList) : c.2.2.1 < t.size :=
      dec.1.symm ▸ hints c member
    have solved := solveConstraints_iff {q with store := t} dec.2 valid norm legal
    constructor
    · rintro ⟨s,z,eq,ok,accept⟩
      cases eq
      exact solved.mp ⟨z,ok,accept⟩
    · intro sat
      obtain ⟨z,ok,accept⟩ := solved.mpr sat
      exact ⟨t,z,rfl,ok,accept⟩

/-- Interleaved equation generation, using the operations of the compiler,
    can start from the empty table and close several bodies. This is a
    proof-level history. It allocates no trace during compilation. -/
inductive History : Store → Meaning → Prop where
  | empty : History {} (fun _ => True)
  | fresh (prior : History s p) (t) :
      History (s.fresh t).2 (fun σ => p σ ∧ annotates t (s.fresh t).1 σ)
  | read (prior : History s p) (v) : History (s.root v).2 p
  | equation (prior : History s p) (bound : Equation.scoped s.size e) (ok : s.solve e = .ok r) :
      History r (fun σ => p σ ∧ e.holds σ)
  | close (q : Problem) (prior : History q.store p) (scope : ∀ c ∈ q.defaults.toList, c.2.2.1 < q.store.size)
      (norm : Normalized q.needs) (ok : solveConstraints q = .ok () z) :
      History z.store (Defaults.WithHints p q.defaults)

theorem History.represents (h : History s p) : Represents s p := by
  induction h with
  | empty => exact represents_empty
  | fresh _ t prev => exact (prev.fresh t).2.2.2
  | read _ v prev => exact prev.root v
  | equation _ bound ok prev =>
    have step := prev.solve _ bound
    rw [ok] at step
    exact step.2
  | close q _ scope norm ok prev =>
    have step := solveConstraints_decides q prev scope norm
    rw [ok] at step
    exact step.1.represents

/-- Repeated binder positions denote the same variable, independently of
    fixed argument or result positions such as Bool. -/
theorem Calls.slot_exact (q : Problem) (h : Represents q.store prior)
    (binder : Var) (allocated : binder < q.store.size) (closed : Option Ty) :
    ∃ i z, Calls.slot @fresh binder closed q = .ok i z ∧ i < z.store.size ∧
      (closed = none → i = binder) ∧
      Represents z.store (fun σ => prior σ ∧ σ i = closed.getD (σ binder)) := by
  cases closed with
  | none => exact ⟨binder,q,rfl,allocated,fun _ => rfl,h.change (by simp)⟩
  | some ty =>
    obtain ⟨i,z,ok,scope,_,_,result⟩ := fresh_spec q h (some ty)
    exact ⟨i,z,ok,scope,by simp,result.change (by simp [annotates])⟩

theorem Calls.instanceArgument_iff (q : Problem) (h : Represents q.store prior)
    (request : TemplateCall) (ty : Ty) :
    (∃ z, Calls.instanceArgument request q = .ok ty z) ↔
    ∀ σ, prior σ → σ request.variable = ty :=
  known_iff q h request.site request.variable ty _

end Vive.Surface.Elaboration
