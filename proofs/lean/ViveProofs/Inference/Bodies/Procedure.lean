-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Arguments

/-! A procedure application checks its arity, relates each actual
    to the corresponding shared parameter and returns the original
    result cell. The source judgment uses a single contract by name. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

def invoke (t : Token) (args : Array Expr) (f : Signature) :=
  Calls.procedure t args f (fun a _ ty => expression a ty) (fun a _ => place a)

def mark (t : Token) (result : Var) : Solve Var := do
  modify fun st => {st with calls := st.calls.insert t.text}
  note t.toSite result (some (.procedure t.text))

theorem sized (eq : args.size = f.params.size) : invoke t args f =
    (Traversal.foldPairsM (actual t) {} args f.params >>= fun _ => mark t f.result) := by
  unfold invoke Calls.procedure Traversal.foldPairsM actual mark
  simp [eq,bind_assoc]
  congr 2
  funext a st
  cases Stream.next? st.fst with
  | none => rfl
  | some pair => obtain ⟨⟨k,i,m⟩,s⟩ := pair; rfl

theorem mismatched (ne : args.size ≠ f.params.size) (q : Problem) :
    ∃ e z, invoke t args f q = .error e z := by
  unfold invoke Calls.procedure
  simp [Ne.symm ne]
  exact ⟨_,_,rfl⟩

theorem mark_defines (t : Token) (ready : Ready q) (bound : i < q.store.size) (val : ∀ σ, σ i = pick (ctx σ)) :
    Defines variableRead q ctx (Rule.value pick) (mark t i q) := by
  let z := {q with calls := q.calls.insert t.text}
  have step : Change q z [] := Change.quiet ready rfl rfl rfl
  change Defines _ _ _ _ (note t.toSite i (some (.procedure t.text)) z)
  exact (note_var step.ready bound val _ _).enter step (fun _ h => h)

theorem lookup_contract {t : Token} (known : q.signatures[t.text]? = some f) (σ : Assignment) :
    (world q σ).procedures t.text = some (contract σ f) := by
  simp [world,known]

def contractAt (q : Problem) (f : Signature) (σ : Assignment) := (world q σ, contract σ f)

theorem captureContract {t : Token} (ctx : Context allowed q) (found : q.signatures[t.text]? = some f) :
    Captures q.store.size (contractAt q f) := by
  intro σ τ eq
  have same := ctx.captures _ _ eq
  refine Prod.ext same ?_
  have p := congrArg (fun w => w.procedures t.text) same
  exact Option.some.inj ((lookup_contract found _).symm.trans (p.trans (lookup_contract found _)))

theorem invocation (start : Ready q) (head : Calls.Named (scope q) t (.procedure f)) (hint : Option Var) :
    ∃ z, Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ z = {q with store := z.store} ∧
      expressionCore (.call t args) hint q = invoke t args f z := by
  rw [expressionCore]
  unfold Calls.generate
  have choose (ty?) (ok : ∀ u, ty? = some u → Ordinary q.env u) :
      (Calls.Scope.select ⟨q.env,q.binder?,q.templates,q.signatures⟩ ty? t).val = .procedure f := selected head ok
  cases hint with
  | none =>
    refine ⟨q,Change.quiet start rfl rfl rfl,fun _ h => h,rfl,?_⟩
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,pure,EStateM.pure]
    rw [choose none (by simp)]
    rfl
  | some i =>
    obtain ⟨ty,z,eq,step,model,ordinary⟩ := typeOf_stable start i
    refine ⟨z,step,model,by cases eq; rfl,?_⟩
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
    simp only [eq,choose ty ordinary]
    rfl

/-- A matching ground signature determines the call’s result type
    and the expected type of each actual argument. -/
def CallRules.Resolves (r : CallRules allowed) (t : Token) :=
  ∀ {path w es f u ds}, w.procedures t.text = some f →
    (r.term (.call t es) path w u ds ↔ u = f.result ∧ r.actuals path w es.toList f.inputs ds)

namespace CallRules

variable (rules : CallRules allowed)

theorem invokes {t : Token} {f : Signature} (resolve : rules.Resolves t)
    (ctx : rules.supports q) (found : q.signatures[t.text]? = some f)
    (plain : ∀ slot ∈ f.params, Copyable q slot.2.1)
    (recur : ∀ a ∈ args, InContext a (rules.term a) rules.basis) :
    Defines variableRead q (world q) (rules.term (.call t args) q.path) (invoke t args f q) := by
  by_cases eq : args.size = f.params.size
  · rw [sized eq]
    obtain ⟨bound,params⟩ := (rules.basic ctx).allocated _ _ found
    have safe : Inputs q f.params.toList :=
      fun slot h => ⟨params _ (Array.mem_toList.mp h),plain _ (Array.mem_toList.mp h)⟩
    let first : Rule (World × Contract) Unit := fun g _ ds => rules.actuals q.path g.1 args.toList g.2.inputs ds
    have old : Defines (ignored Calls.Roots) q (contractAt q f) first (Traversal.foldPairsM (actual t) {} args f.params q) :=
      (rules.arguments args f.params eq ctx safe recur).congr fun _ _ _ => Iff.rfl
    let pick := fun g : (World × Contract) × Unit => g.1.2.result
    have all := Defines.bind (next := fun _ => mark t f.result) (after := Rule.value pick) (captureContract (rules.basic ctx) found)
      old (fun _ _ _ h => mark_defines t h.state.ready (Nat.lt_of_lt_of_le bound h.state.size) (fun _ => rfl))
    refine all.congr ?_
    intro σ v ds
    rw [resolve (lookup_contract found σ)]
    simp [Rule.then,first,Rule.value,pick,contractAt,and_assoc]
    exact and_comm
  obtain ⟨msg,z,err⟩ := mismatched (t := t) eq q
  rw [err]
  intro σ v ds _ typed
  have h := (resolve (lookup_contract found σ)).mp typed
  exact eq (by simpa [contract] using rules.length h.2)

theorem procedure_core (resolve : rules.Resolves t) (ctx : rules.supports q) (available : allowed t) (expected : Option Var)
    (recur : ∀ a ∈ args, InContext a (rules.term a) rules.basis) :
    Defines variableRead q (world q) (rules.term (.call t args) q.path) (expressionCore (.call t args) expected q) := by
  obtain ⟨f,target,params⟩ := (rules.basic ctx).calls t available
  obtain ⟨z,step,preserve,_,run⟩ := invocation (args := args) (rules.basic ctx).ready target expected
  have found : z.signatures[t.text]? = some f := by rw [step.same.signatures]; exact target.2.2
  have done := rules.invokes resolve (rules.after ctx step) found (fun x hit => (params x hit).after step) recur
  rw [same_world step.same,step.same.path] at done
  rw [run]
  exact done.enter step preserve

end CallRules

theorem invokes {t : Token} {f : Signature} (ctx : Context allowed q) (found : q.signatures[t.text]? = some f)
    (plain : ∀ slot ∈ f.params, Copyable q slot.2.1)
    (recur : ∀ a ∈ args, InContext a (typing a) (basis allowed)) :
    Defines variableRead q (world q) (typing (.call t args) q.path) (invoke t args f q) :=
  (callRules allowed).invokes (fun h => procedure_iff h) ctx found plain recur

theorem procedure_core (ctx : Context allowed q) (available : allowed t) (expected : Option Var)
    (recur : ∀ a ∈ args, InContext a (typing a) (basis allowed)) :
    Defines variableRead q (world q) (typing (.call t args) q.path) (expressionCore (.call t args) expected q) :=
  (callRules allowed).procedure_core (fun h => procedure_iff h) ctx available expected recur

end ViveProofs.Inference.Bodies
