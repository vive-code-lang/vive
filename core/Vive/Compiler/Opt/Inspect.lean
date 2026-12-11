import Vive.Compiler.Opt.Request
import Vive.Core.Optimize.Pipeline
import Vive.HostView.ABI
import Vive.Core.SSA.Print
import Vive.Compiler.Opt.Evidence
import Vive.Compiler.Opt.Frontier

namespace Vive.Compiler.Opt
open Core Lean
open Core.Optimizer

private def selected (p : CheckedProc) (site : Option String) : Result (Option (List Nat)) := do
  let some sel := site | return none
  let pcs := selectSites p.code.size sel (matchesSource p sel)
  if pcs.isEmpty then throw s!"no instruction matches {sel} in {p.decl.name}"
  return some pcs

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
    let (history,groups) :=
      if pcs.isNone then ([],[])
      else if proof matches .simplified then (accessEvidence p slot trace.frames trace.accesses preds pc a,[])
      else evidence p slot trace.differences q
    { toBoundDecision := decision w slot q
      source := String.intercalate " " p.decl.body[pc]!.words
      guarded := w.inBounds pc .guarded, full := w.inBounds pc .full
      availableProof := proof.producer, evidence := history, certifiedGroups := groups
      facts := if pcs.isSome then (facts slot trace.differences q).eraseDups else []
      predecessors := preds[pc]!.eraseDups }

/-- A shortest path to reachable strict arithmetic in the selected graph.
    Reverse paths share their tails. Only the returned path is serialized. -/
private def defaultFPPath (g : Checked) (root : String) : Result (List FPSite) := do
  let workers := g.proceduresByName
  let mut seen : Std.HashSet String := {root}
  let mut queue : Array (String × List FPSite) := #[(root,[])]
  for i in [:workers.size] do
    let some (name,path) := queue[i]? | break
    let p := workers[name]!
    let lines := p.decl.body
    let site := fun (pc : Option Nat) (operation : String) =>
      let line := pc.bind fun k => lines[k]?
      {procedure := p.decl.sourceName, location := (line.map (·.location)).getD p.decl.location,
       operation, pc : FPSite}
    if let some (.linked w) := p.decl.nativeLeaf then
      if w.fp then return (site none "compiled dependency" :: path).reverse
    if let some (callee,_) := p.decl.callback then
      unless p.decl.foreignMode.establishesDefault || seen.contains callee do
        seen := seen.insert callee
        queue := queue.push (callee, site none "callback" :: path)
    for (ins,pc) in ← p.reachable do
      match ins with
      | .step (.scalar _ op) .. =>
        if op.arithmetic then
          let words := (lines[pc]?.map (·.words)).getD []
          return (site (some pc) (String.intercalate " " words) :: path).reverse
      | .step (.call callee ..) .. =>
        unless seen.contains callee do
          seen := seen.insert callee
          queue := queue.push (callee, site (some pc) "call" :: path)
      | _ => pure ()
  return []

private def wordGuards (w : Procedure) (pcs : Option (List Nat)) := Id.run do
  let p := w.proc
  let table : StoredWord.Plan p := w.storedWords.orElse fun _ => StoredWord.analyze p true
  let mut rows := #[]
  for pc in pcs.getD (List.range p.code.size) do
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

private def context : EffectContext := {isCallback := (HostView.ABI.direct none).isCallback}

private def worker (graph : Checked) (name : String) (r : Request) (trace : Bool) : Result Procedure := do
  let options := {r.options with observeBounds := if trace then some name else none}
  let some w ← Optimizer.runWorker? graph r.root name r.policy options context
    | throw s!"unknown reachable worker '{name}'"
  return w

/-- Reduction needs the same bounds decisions as inspection, without
    constructing predecessor histories, SSA text or JSON. -/
def boundDecisions (source : Checked) (r : Request) : Result (List BoundDecision) := do
  let (graph,name,_) ← concreteWorker source r
  let w ← worker graph name r false
  let sites := accessSites w.proc (← selected w.proc r.site)
  let slot := SSA.slotName w.proc.decl.slots.toArray
  return sites.map fun (_,q) => decision w slot q

private def rewritten (graph : Checked) (name : String) (r : Request) (stage : RewriteStage) : Result CheckedProc := do
  let input ← graph.procedure name
  if stage == .input then return input
  let retained := Optimizer.retainedInputs graph
  rewriteThrough input retained (EffectPlan.build graph retained context) r.options stage

def inspect (source : Checked) (r : Request) : Result Report := do
  let (graph,name,instances) ← concreteWorker source r
  let base := fun (p : CheckedProc) (pcs : Option (List Nat)) =>
    let ssa := match pcs with
      | some sites => p.graph.formatSites p.decl sites
      | none => p.graph.format p.decl
    {stage := r.stage, worker := name, instances, ssa : Report}
  if let some stage := RewriteStage.parse? r.stage then
    let p ← rewritten graph name r stage
    let result := base p (← selected p r.site)
    if r.json && stage == .input then
      return {result with default_fp_path? := some (← defaultFPPath graph name)}
    return result
  if r.stage == "calls" then
    let plan ← throughCalls graph r.root true r.options context
    let p ← plan.called.graph.procedure name
    return base p (← selected p r.site)
  let w ← worker graph name r true
  let some t := w.inspection | throw "missing optimizer inspection"
  if r.stage == "frontier" then
    let some sel := r.site | throw "frontier inspection requires --at PC|SOURCE"
    let pcs := some (selectSites w.proc.code.size sel (matchesSource w.proc sel))
    let [(_,q)] := (accessSites w.proc pcs).filter (·.1.kind == .bytes)
      | throw "frontier inspection requires exactly one typed byte access"
    let frontier := (descriptorFrontier w.proc t.differences q).setObjVal! "ordinaryProved" (toJson (w.inBounds q.pc))
    return {base w.proc pcs with frontier? := some frontier}
  let pcs ← selected w.proc r.site
  let result := base w.proc pcs
  if r.stage == "guards" then return {result with solver := wordGuards w pcs}
  let solver := Json.mkObj [("certificates",toJson (t.differences.certificates.length + t.differences.replayCount)),
    ("projectedEdges",toJson t.differences.projectedEdges),("visits",toJson t.differences.visits)]
  return {result with solver, accesses := accessReports w t pcs}

def report (source : Checked) (r : Request) : Result Json :=
  toJson <$> inspect source r

end Vive.Compiler.Opt
