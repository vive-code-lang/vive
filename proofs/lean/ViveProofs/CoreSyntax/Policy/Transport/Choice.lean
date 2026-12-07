-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Arguments.Stages
import ViveProofs.CoreSyntax.Call.Binding

/-! Resolve the requested name, binding and types before selecting
    the method implementation (or the ordinary target). The issued
    operation uses that selection and the prepared argument indices. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check
open Vive.Source (Invocation)

def Named (d : Proc) (ln : Line) (spec key : String) (types : List Ty) : Prop :=
  match ln.resolvedCall with
  | some [] => key = spec ∧ types = []
  | some ts => key = spec.takeWhile (· != '<') ∧ types = ts
  | none => ∃ spellings : List String, Vive.Core.nameArg spec = Except.ok (key,spellings) ∧ spellings.mapM (Vive.Core.parseTy d.params) = Except.ok types

theorem named {f : String × List Ty → Result α} {ln : Line} {spec : String} {d : Proc}
    (ok : (match ln.resolvedCall with
      | some [] => pure (spec,[]) >>= f
      | some ts => pure (spec.takeWhile (· != '<'),ts) >>= f
      | none => do
        let (name,spellings) ← Vive.Core.nameArg spec
        pure (name,← spellings.mapM (Vive.Core.parseTy d.params)) >>= f) = .ok value) :
    ∃ key ts, Named d ln spec key ts ∧ f (key,ts) = .ok value := by
  cases e : ln.resolvedCall with
  | none =>
    rw [e] at ok
    obtain ⟨⟨key,ts⟩,at_,ok⟩ := Result.bind_ok ok
    obtain ⟨tys,parsed,ok⟩ := Result.bind_ok ok
    exact ⟨key,tys,by simp only [Named,e]; exact ⟨ts,at_,parsed⟩,ok⟩
  | some types =>
    cases types with
    | nil => rw [e] at ok; exact ⟨spec,[],by simp [Named,e],ok⟩
    | cons ty ts => rw [e] at ok; exact ⟨_,ty::ts,by simp [Named,e],ok⟩

abbrev Actual := Nat × Option CallWindow

def operation (target : Proc) (types : List Ty) (args : List Actual) : Op :=
  .call target.name types (args.map Prod.fst) (args.filterMap Prod.snd)

theorem resolved (ok : resolveCall p methods frame decl ts args = .ok op) :
    ∃ target types, callTarget p methods decl ts = .ok (target,types) ∧ op = operation target types args := by
  unfold resolveCall at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨target,types⟩,selected,ok⟩ := Result.bind_ok ok
  refine ⟨target,types,selected,?_⟩
  repeat' first
    | cases Except.ok.inj ok; rfl
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | split at ok
    | contradiction

structure Choice (p : Program) (scope : ProcedureScope) (methods : MethodTable)
    (d : Proc) (ln : Line) (inv : Invocation) where
  key : String
  spelled : List Ty
  decl : Proc
  inputs : List String
  inferred : List Ty
  actuals : List Actual
  target : Proc
  types : List Ty
  named : Named d ln inv.target key spelled
  lookup : scope.resolveCall d.layoutSite key = .ok decl
  bound : inv.binding.bind key (ValueInputs.bindings d) decl.args.length = .ok inputs
  wiring : Arguments.Wired p.records d ln methods decl inputs spelled inferred
  arity : actuals.length = inputs.length
  selected : callTarget p methods decl inferred = .ok (target,types)
  issued : ∃ frame, resolveCall p methods frame decl inferred actuals = .ok (operation target types actuals)

theorem Choice.typed (c : Choice p scope methods d ln inv) :
    ∃ frame args, callTypes c.decl frame c.spelled args methods = .ok c.inferred := by
  obtain ⟨_,_,_,_,_,h⟩ := c.wiring
  exact ⟨_,_,h⟩

def Choice.op (c : Choice p scope methods d ln inv) := operation c.target c.types c.actuals

theorem Choice.arguments (c : Choice p scope methods d ln inv) :
    c.actuals.length = c.decl.args.length ∧
      (inv.binding.operands = some c.inputs ∨
        (inv.binding.operands = none ∧ c.inputs = (ValueInputs.bindings d).take c.decl.args.length)) := by
  rw [c.arity]
  exact Call.bind_iff.mp c.bound

end ViveProofs.CoreSyntax.Policy.Transport
