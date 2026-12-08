-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Composition

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

theorem expression_none (e : Expr) : expression e = expressionCore e none := by
  rw [Elaboration.expression.eq_def]
  simp

theorem literal_generates (spelling : Token) (value : Nat) :
    Generates (expression (.literal spelling value)) (fun _ => Rule.anchor none) := by
  rw [expression_none, expressionCore]
  exact fun q ready => (fresh_defines ready (by simp)).note spelling.toSite

theorem boolean_generates (site : Site) (value : Bool) :
    Generates (expression (.boolean site value)) (fun _ => Rule.anchor (some boolTy)) := by
  rw [expression_none, expressionCore]
  exact fun q ready => (fresh_defines ready (by simpa using ready.boolean)).note site

theorem local_generates (t : Token) : Generates (expression (.name t)) (fun _ => Rule.local t.text) := by
  rw [expression_none, expressionCore]
  intro q ready
  refine Defines.congr (ctx := named q) (spec := (Rule.local t.text).then (Rule.value Prod.snd)) ?_ ?_
  · apply Defines.bind ready.captures (lookup_defines ready t)
    intro l z cs found
    obtain ⟨ty, u, eq, step, model, good⟩ := typeOf_stable found.state.ready l.var
    have usable : ty.any (· matches .view _ | .host _ | .hostSlice _) = false := by
      cases ty with
      | none => rfl
      | some ty => obtain ⟨n, rfl⟩ := (good _ rfl).1; rfl
    change Defines _ _ _ _ (EStateM.bind (typeOf l.var) _ z)
    rw [EStateM.bind, eq]
    dsimp only
    split
    · rename_i bad
      exact Bool.noConfusion (usable.symm.trans bad)
    obtain ⟨v, write, change, same⟩ := note_stable step.ready t.toSite l.var none
    change Defines _ _ _ _ (note t.toSite l.var none u)
    rw [write]
    apply defines_value (step.then change)
    · rw [same]
      exact model
    · rw [same]
      exact Nat.lt_of_lt_of_le found.result step.size
    · exact fun _ => rfl
  · simp [Rule.local, Rule.then, Rule.value, and_assoc]
    intro _ ty _
    constructor
    · rintro ⟨_, h, rfl, ds⟩; exact ⟨h, ds⟩
    · exact fun h => ⟨ty, h.1, rfl, h.2⟩

def isLiteral : Expr → Bool
  | .literal .. => true
  | _ => false

def UnaryOperator (op : Token) : Prop := op.text = "!" ∨ op.text = "-" ∨ op.text = "~"

def unaryKind (op : Token) (arg : Expr) :=
  if op.text == "-" && !isLiteral arg then Restriction.signed else .numeric

/-- Boolean negation fixes its operand type. Complement and arithmetic negation preserve
    the numeric type. Negating a non-literal requires a signed domain. -/
def unaryRule (op : Token) (arg : Expr) : One :=
  fun path ty result ds =>
    if op.text = "!" then ty = boolTy ∧ result = ty ∧ ds = []
    else result = ty ∧ ds = [⟨path, op.toSite, unaryKind op arg, ty⟩]

def unaryAction (op : Token) (arg : Expr) (i : Var) : Solve Var := do
  if op.text == "!" then specify op.toSite i boolTy
  else require ((unaryKind op arg).test op.toSite i)
  note op.toSite i

theorem unary_equation (t : Token) (a : Expr) :
    expression (.unary t a) = expression a >>= unaryAction t a := by
  rw [expression_none, expressionCore.eq_def]
  unfold unaryAction
  by_cases h : t.text = "!"
  · simp [h]
  · by_cases minus : t.text = "-" <;> cases a <;> simp [h, minus, unaryKind, isLiteral, Restriction.test]

theorem demand_then_note (kind : Restriction) (site : Site) (ready : Ready q) (bound : i < q.store.size)
    (pick : γ → Ty) (ctx : Assignment → γ) (val : ∀ σ, σ i = pick (ctx σ))
    (scope : Captures q.store.size ctx) :
    Defines variableRead q ctx (fun g x ds => x = pick g ∧ ds = [⟨q.path, site, kind, pick g⟩])
      ((do require (kind.test site i); note site i) q) := by
  have operand := requirement_defines (kind := kind) (site := site) ready bound pick val
  have rule := Defines.prepend (next := note site i) (after := Rule.value pick) scope operand
    (fun z _ old => note_var old.ready (Nat.lt_of_lt_of_le bound old.size) val site)
  exact rule.congr (by simp [Rule.prepend, Rule.value, and_comm, and_assoc])

theorem unary_action_generates (t : Token) (a : Expr) :
    GeneratesOne (unaryAction t a) (unaryRule t a) := by
  intro q i ready hi
  have scope : Captures q.store.size fun σ => σ i := fun _ _ eq => eq i hi
  unfold unaryAction
  by_cases h : t.text = "!"
  · simp only [beq_iff_eq, h, ↓reduceIte]
    let pred := fun ty : Ty => ty = boolTy
    have yes := equate_defines (site := t.toSite) (e := .exact i boolTy) (ctx := fun σ => σ i)
      (predicate := pred) ready hi ready.boolean (fun _ => Iff.rfl)
    have rule := Defines.guarded (next := note t.toSite i) (after := Rule.value id) scope yes
      (fun z _ old => note_var old.ready (Nat.lt_of_lt_of_le hi old.size) (fun _ => rfl) t.toSite)
    exact rule.congr (by simp [Rule.guarded, Rule.value, unaryRule, pred, h])
  · simp only [beq_iff_eq, h, ↓reduceIte]
    have rule := demand_then_note (unaryKind t a) t.toSite ready hi id _ (fun _ => rfl) scope
    exact rule.congr (by simp [unaryRule, h])

theorem unary_generates {basis : Basis γ} (inner : Generates (expression a) spec basis) (t : Token) :
    Generates (expression (.unary t a)) (spec.unary (unaryRule t a)) basis := by
  rw [unary_equation]
  exact inner.unary (unary_action_generates t a)

end ViveProofs.Inference
