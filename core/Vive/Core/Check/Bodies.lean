-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.SSA.Build
import Vive.Core.Check.Admission
import Vive.Core.Check.Dispatch
import Vive.Core.Check.Flow
import Vive.Core.Check.LoanLiveness
import Vive.Core.Check.PlaceOperands
import Vive.Core.Check.MatchCalls
import Vive.Core.Check.Resolve
import Vive.Core.Check.Elaboration
import Vive.Core.Methods

/-! Resolve each body once. Collect the available callee exits before
    checking bodies in declaration order. Optional package reuse operates
    on the same candidate and its projected call-preservation plan. -/

namespace Vive.Core.Admission

open Check

structure Body where
  decl : Proc
  code : Array Instr
  scope : Proc
  needs : List CallFrame.Formal

def resolveBody (p : Program) (bodyCalls : ProcedureScope) (methods : MethodTable) (d : Proc) : Result Body := do
  if d.nativeLeaf.isSome || d.isMethod then
    if let some (n,ts) := d.callback then
      if let some target := methods.target? n ts then
        let d := {d with callback := some (target,[])}
        return ⟨d,#[],d,[]⟩
    return ⟨d,#[],d,[]⟩
  let d ← Check.dispatch bodyCalls d
  let (d, matchResults) ← matchCalls p.records bodyCalls d
  let prepared ← Elaboration.prepare p bodyCalls methods d matchResults
  let d := prepared.decl
  let sourceSize := d.body.size -- success cannot fall through into an appended refusal
  let d := Check.expandRefusals d
  let resolvedUses := Slot.resolveUses p.records
  let d := {d with args := d.args.map resolvedUses, locals := d.locals.map resolvedUses}
  let body := ValueInputs.bodyScope d
  let projected := body.locals.any (FieldProjection.isActual ·.name)
  let operands := Check.OperandScope.ofProc body
  let labels := body.labels.foldr (fun (name,pc) table => table.insert name pc) ({} : Std.HashMap String Nat)
  let mut code := #[]
  for h : pc in [:d.body.size] do
    let line := d.body[pc]
    let ins ← atStatement bodyCalls d.origin line (resolveLine p operands labels sourceSize pc line (prepared.callAt pc))
    if let .step op .. := ins then
      if projected && !["read.place","borrow.place"].contains (line.words.headD "") then
        let bad := op.foldOperands none (fun found role i =>
          if (role matches .write | .update | .take) && FieldProjection.isActual (operands.slot i).name then
            some (operands.slot i).name else found) (fun f _ => f)
        if let some field := bad then throw s!"{line.location}: {field} is read-only"
    code := code.push ins
  let (placed, graph) := PlaceOperands.lower prepared.places bodyCalls d code
  return ⟨placed,graph,body,[]⟩

def Body.elaborate (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (b : Body) : Body :=
  let (decl,code) := if b.decl.nativeLeaf.isSome || b.decl.isMethod then (b.decl,b.code) else
    LoanLiveness.elaborate callees withoutErr b.decl b.code
  let sparse := fun (v : Slot) => v.ty matches .slots _
  let needs := if decl.args.any sparse || decl.locals.any sparse then CallFrame.demands code else []
  ⟨decl,code,b.scope,needs⟩

/-- Shared declarations promise both continuations: a caller must tolerate
    a different implementation of the same interface. -/
def quietNames (methods : MethodTable) (imports : Imports) (resolved : List (Result Body)) :=
  let given := Std.HashSet.ofList ((imports.members.filter (·.withoutRefusal)).map (·.signature.name))
  let quiet := resolved.foldl (init := given) fun quiet result => match result with
    | .ok b => if b.decl.fixedExit b.code then quiet.insert b.decl.name else quiet
    | .error _ => quiet
  methods.fixedExits quiet

/-- Only bodies from the same admission unit contribute evidence. Optional
    optimizer summaries in dependency archives cannot strengthen their API. -/
def callPlan (methods : MethodTable) (resolved : List (Result Body)) :=
  let bodies := resolved.filterMap Except.toOption
  let byName := Std.HashMap.ofList (bodies.map fun b => (b.decl.name,b.decl,b.code))
  let lookup := fun name => byName[name]?.bind fun (d,code) => CallFrame.body? methods d code
  CallFrame.inferFrom lookup (bodies.flatMap Body.needs)

structure Bodies where
  program : Program
  callees : Std.HashMap String Proc
  withoutErr : Std.HashSet String
  signatures : SSA.Signatures
  resolved : List (Result Body)
  framePlan : Thunk CallFrame.Plan

def prepareBodies (p : Program) (locals : List Proc) (scope : ProcedureScope)
    (methods : MethodTable) (imports : Imports) : Bodies :=
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  let resolved := locals.map (resolveBody p scope methods)
  let withoutErr := quietNames methods imports resolved
  let resolved := resolved.map fun result => result.map (Body.elaborate callees withoutErr)
  ⟨p,callees,withoutErr,SSA.signatures p.procs,resolved,Thunk.mk fun _ => callPlan methods resolved⟩

def Bodies.plan (c : Bodies) (b : Body) := if b.needs.isEmpty then {} else c.framePlan.get

def Body.input (b : Body) := {b.scope with body := b.decl.body}

def Bodies.admit (c : Bodies) (b : Body) (plan : CallFrame.Plan) : Result CheckedProc := do
  if b.decl.nativeLeaf.isSome || b.decl.isMethod then return CheckedProc.ofCode b.decl b.code #[] #[] c.signatures
  let (unwind,occupied,implicitForgets) ← Check.flow c.program b.input b.code c.withoutErr plan
  return {(CheckedProc.ofFrame b.decl b.code unwind occupied c.signatures) with implicitForgets}

def Bodies.inspect (c : Bodies) (excluded : Std.HashSet String) (result : Result Body) : Result CheckedProc := do
  let b ← result
  let q ← c.admit b (c.plan b)
  return {q with excludesExplicitFault := excluded.contains b.decl.name}

def Bodies.check (c : Bodies) (locals : List Proc) (memo : Option Memo) (excluded : Std.HashSet String) :
    Result (List CheckedProc × List Row) := do
  let some cache := memo | return (← c.resolved.mapM (c.inspect excluded), [])
  let mut procs := #[]
  let mut rows := #[]
  for (signature, result) in locals.zip c.resolved do
    let b ← result
    let plan := c.plan b
    let used := CallFrame.projected plan b.needs
    let key := inputs c.program c.callees c.withoutErr b.decl b.scope b.code used
    let old := cache.restore key c.signatures
    let proc ← cache.refine (← old.elim (c.admit b plan) pure) c.withoutErr
    rows := rows.push ⟨⟨signature,proc,c.withoutErr.contains signature.name⟩,key,old.isSome⟩
    procs := procs.push proc
  return (procs.toList,rows.toList)

end Vive.Core.Admission
