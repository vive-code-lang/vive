-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Arguments
import Vive.Core.Difference.Certificate
import Vive.Core.Optimize.IndexedAccess
import Lean.Data.Json

namespace Vive.Compiler.Opt
open Lean Core Analysis.Difference

private inductive Descriptor where
  | input (home : Nat)
  | window (pc home : Nat)
  deriving BEq

private def sourceAt (p : CheckedProc) (pc : Nat) : Option String :=
  (p.decl.body[pc]?).map fun line => String.intercalate " " line.words

private def Descriptor.json (p : CheckedProc) : Descriptor → Json
  | .input home => Json.mkObj [("kind","input"),("home",toJson home)]
  | .window pc home => Json.mkObj [("kind","window"),("pc",toJson pc),("home",toJson home),
      ("source",toJson (sourceAt p pc))]

private abbrev Origins := Array (Option Descriptor)

private def transfer (op : Op) (pc : Nat) (ok : Bool) (before : Origins) : Origins :=
  match op with
  | .openWindow w => if ok then before.set! w.dst (some (.window pc w.dst)) else before
  | .move src dst => (before.set! src none).set! dst (before[src]?).join
  | _ => match Range.writtenSlots ok op with
    | some homes => homes.foldl (fun row home => row.set! home none) before
    | none => before.map fun _ => none

private def coordinate : SSA.Value → Json
  | .input home => Json.mkObj [("kind","input"),("home",toJson home)]
  | .param pc home => Json.mkObj [("kind","parameter"),("pc",toJson pc),("home",toJson home)]
  | .result pc home ok => Json.mkObj [("kind","result"),("pc",toJson pc),("home",toJson home),("success",toJson ok)]
  | .literal value => Json.mkObj [("kind","literal"),("value",toJson value.toNat)]
  | .vacant | .boolean _ => Json.null

private def scalarIndex (v : SSA.Value) : Option SSA.Value :=
  match v with | .vacant | .boolean _ => none | _ => some v

private def edgeGap (p : CheckedProc) (q : GapPlan.Demand) (src : Nat)
    (edge : Option (Op × Bool)) (cert : GapPlan.Certificate p) : Option Nat := do
  guard (cert.basis.tracks q.low && cert.basis.tracks q.high)
  let before ← cert.states.atPC src
  let t := match edge with
    | some (op,ok) => cert.basis.transfer src q.pc op ok
    | none => cert.basis.jump src q.pc
  let name := GapPlan.atNames t.after
  (t.apply before).bound (name q.low) (name q.high)

private def maxGap (a b : Option Nat) : Option Nat :=
  match a,b with
  | some x,some y => some (max x y)
  | _,_ => a <|> b

-- A refusal that only leads to an exit is not a predecessor of the cut,
-- even when canonical Core places that exit earlier in source order.
private def reachesCut (p : CheckedProc) (cut : Nat) : Array Bool := Id.run do
  let mut predecessors : Array (List Nat) := Array.replicate p.code.size []
  for src in [:p.code.size] do
    for dst in p.code[src]!.successors do
      predecessors := predecessors.modify dst (src :: ·)
  let mut marked := (Array.replicate p.code.size false).set! cut true
  let mut pending := [cut]
  while true do
    let dst :: rest := pending | break
    pending := rest
    for src in predecessors[dst]! do
      if marked[src]! then continue
      marked := marked.set! src true
      pending := src :: pending
  return marked

private def incomingDegrees (p : CheckedProc) (relevant : Array Bool) : Array Nat := Id.run do
  let mut degrees := Array.replicate p.code.size 0
  let mut seen := (Array.replicate p.code.size false).set! 0 true
  let mut pending := [0]
  while true do
    let src :: rest := pending | break
    pending := rest
    for dst in p.code[src]!.successors do
      unless relevant[dst]! do continue
      degrees := degrees.modify dst (· + 1)
      if seen[dst]! then continue
      seen := seen.set! dst true
      pending := dst :: pending
  return degrees

/-- Report only a complete, bounded set of structural predecessors. The
    difference certificates establish bounds; the origin is separate metadata.
    This report is never consumed by the optimizer or native renderer. -/
def descriptorFrontier (p : CheckedProc) (plan : GapPlan.Plan p) (q : GapPlan.Demand) : Json := Id.run do
  let fallback := fun (reason : String) => Json.mkObj [("status","unsupported"),("reason",toJson reason)]
  let .extent home := q.high | return fallback "not a storage extent"
  let slots := p.decl.slots.length
  unless q.pc > 0 && q.pc < p.code.size && home < slots do
    return fallback "expected a non-entry typed access"
  if p.code.size > 128 || slots > 64 then return fallback "procedure budget"
  let relevant := reachesCut p q.pc
  unless relevant[0]! do return fallback "no reachable predecessor"
  let mut degrees := incomingDegrees p relevant
  if degrees[0]! != 0 then return fallback "cyclic predecessor slice"
  let mut states : Array (Option Origins) := Array.replicate p.code.size none
  let entry := (Array.range slots).map fun i => if p.occupiedAt 0 i then some (.input i) else none
  states := states.set! 0 (some entry)
  let mut incoming := #[]
  -- Normalized Core can place acyclic cleanup blocks after their targets.
  -- Visit predecessors before each merge rather than relying on PC order.
  let mut pending := [0]
  while true do
    let src :: rest := pending | break
    pending := rest
    if src == q.pc then break
    let some before := states[src]! | return fallback "missing predecessor origin state"
    let instr := p.code[src]!
    if instr matches .step (.call ..) .. then return fallback "call or preflight in prefix"
    for (dst,edge) in instr.edges (none : Option (Op × Bool)) (fun op ok => some (op,ok)) do
      unless relevant[dst]! do continue
      degrees := degrees.modify dst (· - 1)
      if degrees[dst]! == 0 then pending := dst :: pending
      let after := edge.elim before fun (op,ok) => transfer op src ok before
      if dst == q.pc then
        if incoming.size == 8 then return fallback "incoming edge budget"
        incoming := incoming.push (src,edge,after[home]!)
        continue
      let joined := match states[dst]! with
        | none => after
        | some prev => after.mapIdx fun i origin => if origin == prev[i]! then origin else none
      states := states.set! dst (some joined)
  if degrees[q.pc]! != 0 then return fallback "cyclic predecessor slice"
  if incoming.isEmpty then return fallback "no reachable predecessor"
  let certs := plan.certificatesFor q.high q.low
  let index : Option SSA.Value := match q.low with
    | .zero => do
      let a ← Optimizer.Access.atInstr p.code[q.pc]!
      let .lit i := a.index | none
      return .literal i
    | .word home => (p.graph.valueAt? q.pc home).bind scalarIndex
    | _ => none
  let mut rows := #[]
  let mut allFit := true
  let mut allNamed := true
  let mut allIndexed := index.isSome
  for (src,edge,origin) in incoming do
    let gap := certs.foldl (fun current c => maxGap current (edgeGap p q src edge c)) none
    let status := edge.elim "jump" fun (_,ok) => if ok then "success" else "refusal"
    let exit := if edge.any (fun (_,ok) => !ok) then SSA.Exit.refusal else SSA.Exit.success
    let lowBefore := index.bind fun v => match v with
      | .param pc _ => if pc == q.pc then
          (p.graph.edgeArgument? (.from src exit) v).bind scalarIndex else some v
      | _ => some v
    let indexSource := match lowBefore with
      | some (.result pc _ _) => sourceAt p pc
      | _ => none
    let indexed := lowBefore.isSome
    let fit := origin.isSome && indexed && gap.any (q.width ≤ ·)
    allFit := allFit && fit
    allNamed := allNamed && origin.isSome
    allIndexed := allIndexed && indexed
    rows := rows.push (Json.mkObj [("from",toJson src),("fromSource",toJson (sourceAt p src)),("edge",toJson status),
      ("descriptor",(origin.map (Descriptor.json p)).getD Json.null),
      ("indexBeforeJoin",toJson (lowBefore.map coordinate)),("indexSource",toJson indexSource),
      ("guaranteedGap",toJson gap),("fits",toJson fit)])
  let status := if !allNamed then "unknown-origin" else if !allIndexed then "unknown-index" else "complete"
  return Json.mkObj [("status",status),
    ("pc",toJson q.pc),("descriptorHome",toJson home),("indexAtUse",toJson (index.map coordinate)),
    ("requiredGap",toJson q.width),("edges",toJson rows),("allFit",toJson (allFit && allIndexed))]

end Vive.Compiler.Opt
