import Vive.Compiler.LoopReport
import Vive.Core.SSA.Print
import Vive.Compiler.Opt.Evidence
import Vive.Compiler.Opt.Frontier

namespace Vive.Compiler.Opt
open Core Lean
open Core.Optimizer

/-- Portable probe settings. Host executables and native trust grants remain local. -/
structure ProbeInput where
  inputs : List String := []
  expected : Option Json := none
  disabled : List String := []
  loopProfile : Option String := none
  deriving FromJson, ToJson, BEq

structure Request extends ProbeInput where
  root : String
  worker : Option String := none
  stage : String := "bounds"
  site : Option String := none
  options : Optimizer.Options := {}
  output : Option System.FilePath := none
  saveC : Option System.FilePath := none
  saveCase : Option System.FilePath := none
  json : Bool := false
  emit : String := "ssa"
  replacement : Option String := none
  oracle : Option String := none
  policy : Loops.PolicyFile := {}
  runtime : Option String := none
  nativeFlags : List String := []
  trusted : List String := []
  predicate : String := "kept"

def stages := ["input","borrows","constants","accesses","calls","bounds","guards","frontier","loops","c"]

def parse (r : Request) : List String → Result Request
  | [] => pure r
  | "--proc" :: w :: rest => parse {r with worker := some w} rest
  | "--through" :: s :: rest => do
    unless stages.contains s do throw s!"unknown stage '{s}'"
    parse {r with stage := s} rest
  | "--without" :: p :: rest => do
    parse {r with options := ← r.options.disable p, disabled := r.disabled.insert p} rest
  | "--expect" :: s :: rest => do
    parse {r with expected := ← fromJson? (← Json.parse s)} rest
  | "--use-module" :: src :: impl :: rest =>
    parse {r with nativeFlags := r.nativeFlags ++ ["--use-module",src,impl]} rest
  | flag@"--trust-asm-module" :: path :: rest | flag@"--trust-region-module" :: path :: rest
  | flag@"--trust-foreign-module" :: path :: rest =>
    parse {r with nativeFlags := r.nativeFlags ++ [flag,path]} rest
  | "--runtime" :: path :: rest => parse {r with runtime := some path} rest
  | "--replace" :: op :: rest => parse {r with replacement := some op} rest
  | "--oracle" :: exe :: rest => parse {r with oracle := some exe} rest
  | "--at" :: a :: rest => parse {r with site := some a} rest
  | "--save-c" :: p :: rest => parse {r with saveC := some p} rest
  | "--save-case" :: p :: rest => parse {r with saveCase := some p} rest
  | "--out" :: p :: rest => parse {r with output := some p} rest
  | "--emit" :: e :: rest => do
    unless ["ssa","c","bounds","reference"].contains e do throw "expected --emit ssa, bounds, c or reference"
    parse {r with emit := e} rest
  | "--keep" :: p :: rest => do
    unless ["proved","kept","mismatch"].contains p do throw "expected --keep proved, kept or mismatch"
    parse {r with predicate := p} rest
  | "--json" :: rest => parse {r with json := true} rest
  | "--" :: args => pure {r with inputs := args}
  | other => throw s!"unexpected option {other.head!}"

def selectedSite (p : CheckedProc) (pc : Nat) (atSite : Option String) := atSite.all fun sel =>
  if let some n := sel.toNat? then n == pc else
    (p.decl.body[pc]?).any fun line => line.location == sel || ((String.intercalate " " line.words).splitOn sel).length > 1

def cSource (p : Checked) (r : Request) : Result String := do
  let emit ← prepareExports p r.trusted (policy := r.policy) (options := r.options)
  return (← emit r.root "vive_probe" .external).code

private def facts (p : CheckedProc) (g : GapPlan.Plan p) (q : GapPlan.Demand) :=
  (g.certificatesFor q.high q.low).flatMap fun c =>
    (c.states.atPC q.pc).toList.flatMap fun f =>
      let name := GapPlan.atNames (c.basis.atPC q.pc)
      let toHigh := f.gaps.filter (·.high == name q.high)
      (toHigh ++ f.gaps.filter (fun e => e.low == name q.low && toHigh.any (·.low == e.high))).map fun e =>
        s!"{endpoint p e.low} + {e.width} <= {endpoint p e.high}"

/-- Name the first producer on the actual ordinary-worker decision path. -/
def decisions (w : Optimizer.Procedure) (sel : Option String) : List Json := Id.run do
  let some trace := w.inspection | return []
  let p := w.proc
  let mut preds := Array.replicate p.code.size []
  for h : i in [:p.code.size] do
    for dst in p.code[i].successors do preds := preds.modify dst (i :: ·)
  let mut rows := #[]
  for h : pc in [:p.code.size] do
    let some a := Access.atInstr p.code[pc] | continue
    unless selectedSite p pc sel do continue
    let q := GapPlan.Demand.indexed pc a.owner a.index a.width
    let inBounds := w.inBounds pc
    let proof := w.bounds[pc]!
    let producer := if inBounds then proof.producer else "checked fallback"
    let line := p.decl.body[pc]!
    let evidence := if sel.isSome then facts p trace.differences q else []
    let (history,groups) :=
      if sel.isNone then ([],[])
      else if proof matches .simplified then (accessEvidence p trace.frames trace.accesses preds pc a,[])
      else Opt.evidence p trace.differences q
    let incoming := preds[pc]!.eraseDups
    rows := rows.push <| Json.mkObj [("pc",toJson pc),("location",toJson line.location),
      ("source",toJson (String.intercalate " " line.words)),("proved",toJson inBounds),
      ("guarded",toJson (w.inBounds pc .guarded)),("full",toJson (w.inBounds pc .full)),
      ("producer",toJson producer),("availableProof",toJson proof.producer),("required",toJson s!"{endpoint p q.low} + {q.width} <= {endpoint p q.high}"),
      ("evidence",toJson history),("certifiedGroups",toJson groups),
      ("facts",toJson evidence.eraseDups),("predecessors",toJson incoming)]
  return rows.toList

def concreteWorker (source : Checked) (r : Request) : Result (Checked × String × List (String × String)) := do
  let (graph,names) ← source.reachableNamed r.root
  let name := r.worker.getD r.root
  let resolved ← if (graph.findProc? name).isSome then pure name else
    match names.filter (fun (i,_) => i.spelling == name || i.name == name) with
    | [(_,symbol)] => pure symbol
    | [] => pure name
    | hits => throw ("ambiguous instance: " ++ String.intercalate ", " (hits.map fun (i,_) => i.spelling))
  return (graph,resolved,names.map fun (i,n) => (i.spelling,n))

private structure FPSite where
  procedure : String
  location : String
  operation : String
  pc : Option Nat
  deriving ToJson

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

private def wordGuards (w : Procedure) (r : Request) := Id.run do
  let p := w.proc
  let table : StoredWord.Plan p := w.storedWords.orElse fun _ => StoredWord.analyze p true
  let mut rows := #[]
  for pc in [:p.code.size] do
    let some (.step (.cmp cmp x y) ..) := p.code[pc]? | continue
    unless selectedSite p pc r.site do continue
    let operand := fun (a : Arg) => Id.run do
      let upper := table.upper? pc a
      let origins := match r.site,a,table,upper with
        | some _,.reg slot,some cert,some cap =>
          if cap < StoredWord.wordMax then boundOrigins p cert pc slot cap else []
        | _,_,_,_ => []
      return Json.mkObj [("upper",toJson upper),("origins",toJson origins)]
    rows := rows.push <| Json.mkObj [("pc",toJson pc),
      ("location",toJson (p.decl.body[pc]?.map (·.location))),
      ("left",operand x),("right",operand y),("decision",toJson (w.wordDecision? pc cmp x y))]
  return Json.mkObj [("boundsAvailableInProduction",toJson w.storedWords.isSome),("guards",toJson rows)]

def report (source : Checked) (r : Request) : Result Json := do
  let (graph,resolved,instances) ← concreteWorker source r
  let ctx : EffectContext := {isCallback := (HostView.ABI.direct none).isCallback}
  let stage := r.stage
  let (p,rows,stats) ← if let some boundary := RewriteStage.parse? stage then do
    let input ← graph.procedure resolved
    let retained := Optimizer.retainedInputs graph
    let p ← rewriteThrough input retained (EffectPlan.build graph retained ctx) r.options boundary
    pure (p,[],Json.null)
  else if stage == "calls" then do
    let plan ← throughCalls graph r.root true r.options ctx
    pure (← plan.called.graph.procedure resolved,[],Json.null)
  else do
    let plan ← Optimizer.run graph r.root (ctx := ctx) (policy := r.policy) (options := {r.options with observeBounds := some resolved})
    let some w := plan.procedures.find? (·.proc.decl.name == resolved) | throw s!"unknown reachable worker '{resolved}'"
    let some t := w.inspection | throw "missing optimizer inspection"
    if stage == "guards" then pure (w.proc,[],wordGuards w r)
    else if stage == "frontier" then do
      let some sel := r.site | throw "frontier inspection requires --at PC|SOURCE"
      let sites := w.proc.code.toList.zipIdx.filterMap fun (ins,pc) => do
        guard (selectedSite w.proc pc (some sel))
        let a ← Access.atInstr ins
        guard (a.kind == .bytes)
        return GapPlan.Demand.indexed pc a.owner a.index a.width
      let [q] := sites | throw "frontier inspection requires exactly one typed byte access"
      let frontier := (descriptorFrontier w.proc t.differences q).setObjVal! "ordinaryProved" (toJson (w.inBounds q.pc))
      pure (w.proc,[],frontier)
    else
      pure (w.proc,decisions w r.site,Json.mkObj [("certificates",toJson (t.differences.certificates.length + t.differences.replayCount)),
      ("projectedEdges",toJson t.differences.projectedEdges),("visits",toJson t.differences.visits)])
  let selected := (List.range p.code.size).filter fun pc => selectedSite p pc r.site
  if r.site.isSome && selected.isEmpty then throw s!"no instruction matches {r.site.get!} in {resolved}"
  let ir := p.graph.format p.decl
  let ir := if r.site.isNone then ir else String.intercalate "\n" <|
    (ir.splitOn "\n").filter fun line => selected.any fun pc => line.startsWith s!"  [{pc}]"
  let fp ← if r.json && stage == "input" then
    pure [("default_fp_path", toJson (← defaultFPPath graph resolved))] else pure []
  return Json.mkObj (fp ++ [("stage",toJson stage),("worker",toJson resolved),("ssa",toJson ir),
    ("accesses",toJson rows),("solver",if stage == "frontier" then Json.null else stats),
    ("instances",toJson instances)] ++
    (if stage == "frontier" then [("frontier",stats)] else []))

def display (j : Json) (r : Request) : Result String := do
  if r.json then return j.pretty
  let ir ← j.getObjValAs? String "ssa"
  let rows ← j.getObjValAs? (List Json) "accesses"
  let mut lines := #[ir]
  if r.stage == "guards" then lines := lines.push (← j.getObjVal? "solver").pretty
  if r.stage == "frontier" then lines := lines.push (← j.getObjVal? "frontier").pretty
  if r.stage == "bounds" then
    lines := lines.push s!"solver {(← j.getObjVal? "solver").compress}"
    for row in rows do
      lines := lines ++ #[s!"[{← row.getObjValAs? Nat "pc"}] {← row.getObjValAs? String "location"}  {← row.getObjValAs? String "required"}  {← row.getObjValAs? String "producer"}",
        "  available: " ++ String.intercalate ", " (← row.getObjValAs? (List String) "facts")]
      if r.site.isSome && !(← row.getObjValAs? Bool "proved") then
        let groups ← row.getObjValAs? (List Json) "certifiedGroups"
        if groups.isEmpty then
          lines := lines.push (if r.options.differenceBounds then "  no certified group covers this relation" else "  difference-bounds disabled")
        for g in groups do
          lines := lines.push s!"  guaranteed gap {(← g.getObjVal? "gap").compress}, incoming {(← g.getObjVal? "incoming").compress}"
      for e in ← row.getObjValAs? (List Json) "evidence" do
        lines := lines.push s!"  {← e.getObjValAs? String "effect"} on {← e.getObjValAs? String "edge"} [{← e.getObjValAs? Nat "pc"}] {← e.getObjValAs? String "source"}: {← e.getObjValAs? String "relation"}"
  return String.intercalate "\n" lines.toList

end Vive.Compiler.Opt
