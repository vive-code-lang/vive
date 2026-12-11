import Vive.Compiler.Opt.Request
import Vive.Core.Optimize.Pipeline
import Vive.Core.Native.Module
import Vive.Compiler.Opt.Input
import Vive.Compiler.Opt.Evidence
import Vive.Compiler.Opt.Frontier

namespace Vive.Compiler.Opt
open Core Lean
open Core.Optimizer

private def accessSites (p : CheckedProc) (pcs : Option (List Nat)) : List (Access × GapPlan.Demand) :=
  (pcs.getD (List.range p.code.size)).filterMap fun pc => do
    let a ← Access.atInstr p.code[pc]!
    return (a,GapPlan.Demand.indexed pc a.owner a.index a.width)

/-- The first producer on the ordinary worker's decision path. -/
private def decision (w : Procedure) (slot : Nat → String) (q : GapPlan.Demand) : BoundDecision :=
  let proved := w.inBounds q.pc
  let producer := if proved then w.bounds[q.pc]!.producer else "checked fallback"
  ⟨q.pc,w.proc.decl.body[q.pc]!.location,proved,producer,relation slot ⟨q.low,q.high,q.width⟩⟩

private def accessReports (w : Procedure) (trace : Optimizer.Inspection w.proc)
    (pcs : Option (List Nat)) : List AccessReport := Id.run do
  let p := w.proc
  let sites := accessSites p pcs
  if sites.isEmpty then return []
  let slot := SSA.slotName p.decl.slots.toArray
  let mut preds := Array.replicate p.code.size []
  for h : i in [:p.code.size] do
    for dst in p.code[i].successors do preds := preds.modify dst (i :: ·)
  return sites.map fun (a,q) =>
    let pc := q.pc
    let proof := w.bounds[pc]!
    -- Only detailed reports replay compressed certificates. Reuse them
    -- for both the incoming facts and their history.
    let certs := if pcs.isSome then trace.differences.certificatesFor q.high q.low else []
    let (history,groups) :=
      if pcs.isNone then ([],[])
      else if proof matches .simplified then (accessEvidence p slot trace.frames trace.accesses preds pc a,[])
      else evidence p slot certs q
    { toBoundDecision := decision w slot q
      source := String.intercalate " " p.decl.body[pc]!.words
      guarded := w.inBounds pc .guarded, full := w.inBounds pc .full
      availableProof := proof.producer, evidence := history, certifiedGroups := groups
      facts := (facts slot certs q).eraseDups
      predecessors := preds[pc]!.eraseDups }

private def wordGuards (w : Procedure) (pcs : Option (List Nat)) := Id.run do
  let p := w.proc
  let sites := pcs.getD (List.range p.code.size)
  let table : StoredWord.Plan p := w.storedWords.orElse fun _ =>
    if sites.any (fun pc => p.code[pc]! matches .step (.cmp ..) ..) then StoredWord.analyze p true else none
  let mut rows := #[]
  for pc in sites do
    let .step (.cmp cmp x y) .. := p.code[pc]! | continue
    let operand := fun (a : Arg) => Id.run do
      let upper := table.upper? pc a
      let origins := match pcs,a,table,upper with
        | some _,.reg slot,some cert,some cap =>
          if cap < StoredWord.wordMax then boundOrigins p cert pc slot cap else []
        | _,_,_,_ => []
      return Json.mkObj [("upper",toJson upper),("origins",toJson origins)]
    rows := rows.push <| Json.mkObj [("pc",toJson pc),
      ("location",toJson (p.decl.body[pc]?.map (·.location))),
      ("left",operand x),("right",operand y),("decision",toJson (w.wordDecision? pc cmp x y))]
  return Json.mkObj [("boundsAvailableInProduction",toJson w.storedWords.isSome),("guards",toJson rows)]

private def context (boundary : Native.CallBoundary) : EffectContext :=
  boundary.context (fun _ => CallSummary.unknown) (.direct none)

private def Selection.plan (s : Selection) (r : Request) (trace : Bool)
    (boundary : Native.CallBoundary := .bare) : Result Procedure := do
  let options := {r.options with observeBounds := if trace then some s.worker else none}
  let some w ← Optimizer.runWorker? s.graph s.root s.worker r.policy options (context boundary)
    | throw s!"unknown reachable worker '{s.worker}'"
  return w

/-- Reduction needs the same bounds decisions as inspection, without
    constructing predecessor histories, SSA text or JSON. -/
def Root.boundDecisions (entry : Root) (r : Request) : Result (List BoundDecision) := do
  let s ← entry.select r.worker
  let w ← s.plan r false
  let sites := accessSites w.proc (← selected w.proc r.site)
  let slot := SSA.slotName w.proc.decl.slots.toArray
  return sites.map fun (_,q) => decision w slot q

/-- Both the emitted worker and direct inspection use the same site projection. -/
def guardDecisions (w : Procedure) (site : Option String) : Result (Option (List Nat) × Json) := do
  let pcs ← selected w.proc site
  return (pcs,wordGuards w pcs)

def Selection.inspect (s : Selection) (r : Request) : Result Report := do
  let base := s.report r.stage
  if let some stage := RewriteStage.parse? r.stage then
    if stage == .input then return ← s.input r.site r.json
    let input ← s.graph.procedure s.worker
    let retained := Optimizer.retainedInputs s.graph
    let p ← rewriteThrough input retained (EffectPlan.build s.graph retained (context .bare)) r.options stage
    return base p (← selected p r.site)
  if r.stage == "calls" then
    let plan ← throughCalls s.graph s.root true r.options (context .bare)
    let p ← plan.called.graph.procedure s.worker
    return base p (← selected p r.site)
  if r.stage == "guards" then
    let w ← s.plan r false .host
    let (pcs,solver) ← guardDecisions w r.site
    return {base w.proc pcs with solver}
  let w ← s.plan r true
  let some t := w.inspection | throw "missing optimizer inspection"
  if r.stage == "frontier" then
    let some sel := r.site | throw "frontier inspection requires --at PC|line:N|SOURCE"
    let pcs := some (matchingPCs w.proc sel)
    let [(_,q)] := (accessSites w.proc pcs).filter (·.1.kind == .bytes)
      | throw "frontier inspection requires exactly one typed byte access"
    let frontier := (descriptorFrontier w.proc t.differences q).setObjVal! "ordinaryProved" (toJson (w.inBounds q.pc))
    return {base w.proc pcs with frontier? := some frontier}
  let pcs ← selected w.proc r.site
  let result := base w.proc pcs
  let solver := Json.mkObj [("certificates",toJson (t.differences.certificates.length + t.differences.replayCount)),
    ("projectedEdges",toJson t.differences.projectedEdges),("visits",toJson t.differences.visits)]
  return {result with solver, accesses := accessReports w t pcs}

end Vive.Compiler.Opt
