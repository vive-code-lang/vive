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
  | some ts => key = Elaboration.resolvedName spec ∧ types = ts
  | none => ∃ spellings : List String, Vive.Core.nameArg spec = Except.ok (key,spellings) ∧ spellings.mapM (Vive.Core.parseTy d.params) = Except.ok types

theorem named (ok : Elaboration.readTarget d.params ln spec = .ok (key,types)) :
    Named d ln spec key types := by
  cases e : ln.resolvedCall with
  | none =>
    simp only [Elaboration.readTarget,e] at ok
    obtain ⟨⟨_,spellings⟩,raw,ok⟩ := Result.bind_ok ok
    obtain ⟨_,parsed,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    simp only [Named,e]
    exact ⟨spellings,raw,parsed⟩
  | some ts =>
    cases ts <;> simp only [Elaboration.readTarget,e] at ok <;> cases Except.ok.inj ok <;> simp [Named,e]

abbrev Actual := Nat × Option CallWindow

def operation (target : Proc) (types : List Ty) (args : List Actual) : Op :=
  .call target.name types (args.map Prod.fst) (args.filterMap Prod.snd)

theorem resolved (ok : resolveCall p methods (.ofProc frame) decl ts args inputs = .ok op) :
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

structure Choice (p : Program) (scope : ProcedureScope) (methods : MethodLookup)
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
  lookup : scope.resolveAt d.layoutSite ln.issuedIn key = .ok decl
  bound : inv.binding.bind key (ValueInputs.bindings d) decl.args.length = .ok inputs
  wiring : Arguments.Wired p.records d ln methods decl inputs spelled inferred actuals
  selected : callTarget p methods decl inferred = .ok (target,types)
  issued : ∃ frame, resolveCall p methods (.ofProc frame) decl inferred actuals inputs = .ok (operation target types actuals)

/-- The lexical request names the original call. If that name is an alias
    and dispatch replaces the method, the physical row identifies the
    requested declaration so the role can travel to another package. -/
def Choice.carrier (c : Choice p scope methods d ln inv) : Invocation :=
  {inv with target := if c.target.name == c.decl.name || c.key == c.decl.name then inv.target else c.decl.name}

/-- Keep the inferred operands and spawn authority of the declaration. -/
def annotated (c : Choice p scope methods d ln inv) (site : Line) :=
  {site with
    content := if c.target.name == c.decl.name || c.key == c.decl.name then site.content else .invoke c.carrier
    requiresSpawn := site.requiresSpawn || c.decl.spawn? == some true
    resolvedCall := if c.target.name == c.decl.name then site.resolvedCall else some c.inferred}

theorem Choice.carried (c : Choice p scope methods d ln inv) (hit : site.content.call? = .ok (some inv)) :
    (annotated c site).content.call? = .ok (some c.carrier) := by
  unfold annotated
  dsimp only
  split
  · rename_i direct
    simpa only [Choice.carrier,direct,↓reduceIte] using hit
  rfl

theorem Choice.typed (c : Choice p scope methods d ln inv) :
    ∃ frame args, callTypes c.decl (.ofProc frame) c.spelled args methods = .ok c.inferred := by
  obtain ⟨_,_,_,_,_,h,_⟩ := c.wiring
  exact ⟨_,_,h⟩

def Choice.op (c : Choice p scope methods d ln inv) := operation c.target c.types c.actuals

theorem Choice.arity (c : Choice p scope methods d ln inv) : c.actuals.length = c.inputs.length := by
  obtain ⟨_,_,_,names,read,_,issued⟩ := c.wiring
  simp [Arguments.width issued,Arguments.width read,Arguments.width names,(Call.bind_iff.mp c.bound).1]

theorem Choice.arguments (c : Choice p scope methods d ln inv) :
    c.actuals.length = c.decl.args.length ∧
      (inv.binding.operands = some c.inputs ∨
        (inv.binding.operands = none ∧ c.inputs = (ValueInputs.bindings d).take c.decl.args.length)) := by
  rw [c.arity]
  exact Call.bind_iff.mp c.bound

end ViveProofs.CoreSyntax.Policy.Transport
