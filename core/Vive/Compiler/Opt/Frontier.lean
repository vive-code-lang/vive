-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.Difference.Certificate
import Lean.Data.Json

namespace Vive.Compiler.Opt
open Lean Core Analysis.Difference

private def coordinate : SSA.Value → Json
  | .input home => Json.mkObj [("kind","input"),("home",toJson home)]
  | .param pc home => Json.mkObj [("kind","parameter"),("pc",toJson pc),("home",toJson home)]
  | .result pc home ok => Json.mkObj [("kind","result"),("pc",toJson pc),("home",toJson home),("success",toJson ok)]
  | .literal value => Json.mkObj [("kind","literal"),("value",toJson value.toNat)]
  | .vacant | .boolean _ => Json.null

/-- A byte store changes contents while retaining its input descriptor.
    A parameter has one origin when all its incoming names lead to it. -/
private def descriptorName? (g : SSA.Graph) (v : SSA.Value) : Option SSA.Value := do
  let parents (x : SSA.Value) : List SSA.Value := match x with
    | .param .. => (g.parameter? x).elim [] (·.inputs)
    | .result pc _ true => match g.sites[pc]!.instruction with
      | .step (.byteStore slot ..) .. => slot.input?.toList
      | _ => []
    | _ => []
  let first := parents v
  if first.isEmpty then return v
  let sources := Analysis.Reachable.collectFromRoots first (fun x => (x,parents x))
    (.ok ∘ Prod.snd) fun (x,ps) => if ps.isEmpty then [x] else []
  let [origin] ← sources.toOption | none
  return origin

private def descriptor? (p : CheckedProc) (source : Nat → Option String) : SSA.Value → Option Json
  | v@(.input _) => some (coordinate v)
  | .result pc home true => do
    guard (p.code[pc]! matches .step (.openWindow ..) ..)
    return Json.mkObj [("kind","window"),("home",toJson home),("pc",toJson pc),("source",toJson (source pc))]
  | _ => none

/-- Incoming arguments at this instruction are selected by the same edge.
    A value defined before this join already has a single SSA name. -/
private def incoming (g : SSA.Graph) (pc : Nat) (v : Option SSA.Value) : SSA.Edge → Option SSA.Value :=
  if let some x@(.param k _) := v then
    if k == pc then
      let param := g.parameter? x
      fun e => param.map (·.onEdge e)
    else fun _ => v
  else fun _ => v

private def edgeGap (p : CheckedProc) (q : GapPlan.Demand) (src : Nat)
    (exit : SSA.Exit) (cert : GapPlan.Certificate p) : Option Nat := do
  guard (cert.basis.tracks q.low && cert.basis.tracks q.high)
  let before ← cert.states.atPC src
  let t := match p.code[src]! with
    | .step op .. => cert.basis.transfer src q.pc op (exit == SSA.Exit.success)
    | _ => cert.basis.jump src q.pc
  let name := GapPlan.atNames t.after
  (t.apply before).bound (name q.low) (name q.high)

private def operands? : SSA.Instr → Option (SSA.Binding × SSA.Word)
  | .step (.byteLoad _ v i _) .. | .step (.byteStore v i ..) .. => some (v,i)
  | _ => none

/-- Report a descriptor and index for each incoming control-flow edge.
    Bounds come from the chosen worker’s difference certificates. -/
def descriptorFrontier (p : CheckedProc) (plan : GapPlan.Plan p) (q : GapPlan.Demand) : Json := Id.run do
  let fallback := fun (reason : String) => Json.mkObj [("status","unsupported"),("reason",toJson reason)]
  if q.pc == 0 then return fallback "expected a non-entry typed access"
  let some (slot,offset) := operands? p.graph.sites[q.pc]!.instruction | return fallback "not a storage extent"
  let .ok flow := p.graph.flow.get | return fallback "no reachable predecessor"
  let certs := plan.certificatesFor q.high q.low
  let source := fun (pc : Nat) => (p.decl.body[pc]?).map fun line => String.intercalate " " line.words
  let index := offset.value?
  let view := incoming p.graph q.pc slot.input?
  let select := incoming p.graph q.pc index
  let mut rows := #[]
  let mut allFit := true
  let mut allNamed := true
  let mut allIndexed := index.isSome
  for h : src in [:p.code.size] do
    unless flow.live[src]! do continue
    let ins := p.code[src]
    if let .step _ yes no := ins then
      if yes != q.pc && no != q.pc then continue
    for (dst,exit) in SSA.successors ins do
      unless dst == q.pc do continue
      let edge := SSA.Edge.from src exit
      let gap := (certs.filterMap (edgeGap p q src exit)).max?
      let status := if ins matches .jump .. then "jump" else
        match exit with | .success => "success" | .refusal => "refusal" | .preflight => "preflight"
      let origin := view edge >>= descriptorName? p.graph >>= descriptor? p source
      let lowBefore := select edge
      let indexSource := match lowBefore with
        | some (.result pc _ _) => source pc
        | _ => none
      let indexed := lowBefore.isSome
      let fit := origin.isSome && indexed && gap.any (q.width ≤ ·)
      allFit := allFit && fit
      allNamed := allNamed && origin.isSome
      allIndexed := allIndexed && indexed
      rows := rows.push (Json.mkObj [("from",toJson src),("fromSource",toJson (source src)),("edge",toJson status),
        ("descriptor",toJson origin),
        ("indexBeforeJoin",toJson (lowBefore.map coordinate)),("indexSource",toJson indexSource),
        ("guaranteedGap",toJson gap),("fits",toJson fit)])
  if rows.isEmpty then return fallback "no reachable predecessor"
  let status := if !allNamed then "unknown-origin" else if !allIndexed then "unknown-index" else "complete"
  return Json.mkObj [("status",status),
    ("pc",toJson q.pc),("descriptorHome",toJson slot.home),("indexAtUse",toJson (index.map coordinate)),
    ("requiredGap",toJson q.width),("edges",toJson rows),("allFit",toJson (allFit && allIndexed))]

end Vive.Compiler.Opt
