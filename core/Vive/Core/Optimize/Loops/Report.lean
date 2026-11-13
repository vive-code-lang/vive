-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Optimize.Loops.Affine.Projection
import Vive.Core.SSA.Print
import Vive.JsonOutput

/-! Read-only projections of the region facts and alternatives consumed by a backend. -/
namespace Vive.Core.Loops.Report

open Vive.JsonOutput (encode object)

def name [Repr α] (value : α) : String :=
  ((reprStr value).splitOn ".").getLast!

private def argName (slot : Nat → String) : Arg → String
  | .reg i => "%" ++ slot i
  | .lit n => toString n

private def relationName : IR.WordRelation → String
  | .equal => "=" | .different => "!=" | .less => "<"
  | .atMost => "<=" | .greater => ">" | .atLeast => ">="

private def edgeJSON (slot : Nat → String) (k : Continuation) : JsonOutput.Value :=
  object [("edge", encode (SSA.edgeName k.edge)), ("target", encode k.target),
    ("arguments", encode (k.arguments.map fun (parameter, incoming) =>
      object [("parameter", encode (SSA.valueName slot parameter)),
              ("incoming", encode (SSA.valueName slot incoming))]))]

private def spanFields (slot : Nat → String) (s : Span) := [
  ("pc", encode s.pc), ("view", encode (slot s.view)), ("width", encode s.width),
  ("base", encode (argName slot s.base)), ("scale", encode s.scale),
  ("offset", encode s.offset), ("step", encode s.step)]

private def factsJSON (slot : Nat → String) (facts : Facts p) : JsonOutput.Value :=
  let trip := facts.trip.map fun t => object [
    ("test", encode t.test), ("counter", encode (slot t.counter)), ("step", encode t.step),
    ("phase", encode t.phase), ("comparison", encode (relationName t.relation)),
    ("limit", encode (argName slot t.limit)), ("kind", encode (name t.kind)),
    ("postTest", encode t.postTest), ("body", encode t.body), ("exit", encode t.exit)]
  let recurrences := facts.recurrences.map fun r => object [
    ("value", encode (SSA.valueName slot r.value)), ("step", encode r.step),
    ("initial", encode (r.initial.map fun (e,v) => (SSA.edgeName e, SSA.valueName slot v)))]
  let spans := facts.accesses.map fun s => object (spanFields slot s)
  object [("trip", encode trip), ("recurrences", encode recurrences), ("spans", encode spans)]

private def operandJSON : Arg → JsonOutput.Value
  | .reg i => object [("slot",encode i)]
  | .lit n => object [("literal",encode n.toNat)]

private def indexJSON (i : Affine.Index) :=
  object [("base",encode i.base), ("offset",encode i.offset),
    ("terms",encode (i.terms.map fun t =>
      object [("axis",encode t.axis), ("coefficient",encode t.scale), ("divisor",encode t.divisor)]))]

private def dimensionJSON (dim : Affine.Dimension) :=
  object [("counter",encode dim.home), ("limit",operandJSON dim.limit),
    ("maximum",encode dim.maximum), ("dependent",encode (dim.dependent.map indexJSON))]

structure Recipe where
  label : String
  guards : Option (List String) := none
  dimensions : Array Affine.Dimension := #[]
  preflight : Option (Nat × Array Span) := none
  tiling : Option Nat := none
  shuffleTile : Bool := false

private def location (p : CheckedProc) (pc : Nat) :=
  (p.decl.body[pc]?.map (·.location)).getD p.decl.location

private def spanAccess (p : CheckedProc) (s : Span) : String :=
  if p.code[s.pc]! matches .step (.store ..) .. | .step (.byteStore ..) .. then "write" else "read"

private def spanEdges (p : CheckedProc) (s : Span) :=
  (SSA.successors p.code[s.pc]!).map fun (dst,kind) => Continuation.ofEdge p (.from s.pc kind) dst

private def workJSON (w : Work) := object [
  ("arithmetic", encode w.arithmetic), ("loads", encode w.loads), ("stores", encode w.stores),
  ("branches", encode w.branches), ("calls", encode w.calls), ("conversions", encode w.conversions)]

private def costJSON (c : Cost) (q : Quote) :=
  object [("scalar",workJSON c.scalar),("scalarGroup",workJSON c.scalarGroup),("dispatch",workJSON c.dispatch),("group",workJSON c.grouped),("entry",workJSON c.entry),
    ("recovery",workJSON c.recovery),("width",encode c.lanes),("trips",encode c.trips),
    ("breakEven",encode q.breakEven),("groupSaving",encode q.groupSaving),
    ("setup",encode q.setup),("growthBytes",encode q.growthBytes),("score",encode q.score),
    ("observedWork",encode (q.observedWork.map fun (scalar,planned) => [scalar,planned]))]

private def exitJSON (slot : Nat → String) (words : List Nat) (exit : TerminalWords.Exit) :=
  object [("returns",encode exit.ok), ("values",encode ((words.zip exit.words).map fun (i,a) =>
    object [("home",encode (slot i)),("value",encode (argName slot a))]))]

private def regionContract (slot : Nat → String) (o : Offer p stored) : List (String × JsonOutput.Value) := Id.run do
  let replay := fun pc => object [("mode",encode "scalar"),("entry",encode pc)]
  match o.implementation with
  | .linearFold f =>
    let exit := match f.exit with
      | .complete pc => object [("mode",encode "complete"),("target",encode pc)]
      | .replay => replay o.entry
    return [("readView",encode (slot f.view)),("publishes",encode [slot f.index,slot f.state]),
      ("exit",exit),("fallback",replay o.entry)]
  | .record words r =>
    let terminal := exitJSON slot words
    let complete := fun e => object [("mode",encode "complete"),("return",terminal e)]
    let (exit,short) := match r.action with
      | .validate e short => (complete e,short)
      | .replay how short _ =>
        (match how with
          | .stable e => complete e
          | .afterRow e => object [("mode",encode "after-row"),("return",terminal e)]
          | .scalar => replay o.entry, short)
    return [("readView",encode (slot r.view)),("publishes",encode (words.map slot)),
      ("exit",exit),("shortRow",short.elim (replay o.entry) complete),
      ("fallback",replay o.entry)]
  | _ => return []

private def offerJSON (p : CheckedProc) {stored : StoredWord.Plan p} (slot : Nat → String) (selection : Selection p stored) (describe : Offer p stored → Recipe)
    (i : Nat) (o : Offer p stored) : JsonOutput.Value :=
  let recipe := describe o
  let domain := if recipe.dimensions.isEmpty then [] else
    [("rank",encode recipe.dimensions.size), ("dimensions",encode (recipe.dimensions.map dimensionJSON))]
  let tiling := recipe.tiling.toList.map fun width => ("tiling",object [
    ("width",encode width),("shuffleTile",encode recipe.shuffleTile)])
  let preflight := recipe.preflight.toList.map fun (test,spans) => ("preflight",object [
    ("entry",encode o.entry), ("tripTest",encode test), ("sites",encode (spans.map fun span =>
      object (spanFields slot span ++ [("access",encode (spanAccess p span)),
        ("location",encode (location p span.pc)), ("edges",encode ((spanEdges p span).map (edgeJSON slot)))])))])
  object (regionContract slot o ++ domain ++ preflight ++ tiling ++ [("entry", encode o.entry), ("location", encode (location p o.entry)),
    ("kind", encode (name o.kind)), ("index", encode o.profileIndex), ("recipe", encode recipe.label),
    ("members", encode o.members),
    ("targets", encode (["c"] : List String)), ("disposition", encode (name (selection.dispositionAt i))),
    ("guards", encode recipe.guards), ("cost", costJSON o.cost selection.quotes[i]!)])

/-- Associate each choice with its source once. An outer schedule can cover a
    child or a sibling loop even though its own entry is in a different region. -/
private def coverage (r : Region) (s : Selection p stored) : Array Nat :=
  s.chosen.filterMap fun o => if o.members.contains r.header || o.entry == r.header then some o.entry else none

private def missingSpans (p : CheckedProc) (r : Region) (f : Facts p) :=
  r.members.filter fun pc =>
    (Optimizer.Access.atInstr p.code[pc]!).isSome && !f.accesses.any (·.pc == pc)

private def domainJSON (r : Affine.Region) := object [
  ("rows",operandJSON r.rows), ("columns",operandJSON r.columns),
  ("rowCap",encode r.caps.rows), ("columnCap",encode r.caps.columns),
  ("fixedInputs",encode (r.constants.map fun (home,n) => (home,n.toNat))),
  ("disjointViews",encode r.disjoint), ("dimensions",encode (r.dimensions.map dimensionJSON))]

private def stageJSON (stage : Affine.Stage) := object [
  ("row",encode stage.row), ("column",encode stage.column),
  ("sourceRelations",encode (stage.relations.map fun relation =>
    object [("view",encode relation.view), ("width",encode relation.width),
      ("write",encode relation.write), ("index",indexJSON relation.index)])),
  ("accesses",encode (stage.accesses.map fun access =>
    let at_ := access.address
    object [("view",encode access.view), ("width",encode access.width), ("write",encode access.write),
      ("base",encode at_.base), ("offset",encode at_.offset),
      ("rowCoefficient",encode at_.row), ("rowDivisor",encode at_.rowDivisor),
      ("columnCoefficient",encode at_.column), ("columnDivisor",encode at_.columnDivisor)]))]

/-- Extra legality queries requested by the inspector, including schedules
    the ordinary planner declined before spending time on dependence solving. -/
def affineJSON (assessments : Array Affine.Assessment) : JsonOutput.Value :=
  encode (assessments.map fun a =>
    let fusion := a.fusion.map fun f => object [
      ("nextHeader",encode f.nextHeader), ("legal",encode f.legal), ("reason",encode f.reason),
      ("domain",domainJSON f.projection), ("stages",encode (f.projection.stages.map stageJSON))]
    object [("header",encode a.header), ("domain",encode (a.projection.map domainJSON)),
      ("stages",encode (a.projection.map fun r => r.stages.map stageJSON)),
      ("interchangeProved",encode a.legalInterchange), ("tileProved",encode a.legalTile),
      ("preferred",encode (a.preferred.map Affine.Kind.name)), ("reason",encode a.reason),
      ("fusion",encode fusion)])

def affineText (a : Affine.Assessment) : String :=
  let choices := (if a.legalInterchange then ["interchange"] else []) ++ (if a.legalTile then ["tile"] else [])
  let proved := if choices.isEmpty then "" else "proved " ++ String.intercalate " and " choices
  let reason := if a.reason.isEmpty then (a.preferred.map (fun k => "preferred " ++ k.name)).getD "" else a.reason
  let fusion := a.fusion.map fun f => s!"fusion with ^{f.nextHeader}: " ++ (if f.legal then "proved" else f.reason)
  s!"  affine ^{a.header}: " ++ String.intercalate ", " (([proved,reason] ++ fusion.toList).filter (!·.isEmpty))

def json (p : CheckedProc) {stored : StoredWord.Plan p} (info : Info p) (facts : Nat → Facts p) (s : Selection p stored)
    (describe : Offer p stored → Recipe) : JsonOutput.Value := Id.run do
  let slots := p.decl.slots.toArray
  let slot := fun i => (slots[i]?).elim (toString i) (·.name)
  let regions := info.regions.map fun r =>
    let f := facts r.header
    object [
    ("header", encode r.header), ("location", encode (location p r.header)),
    ("members", encode r.members), ("parent", encode r.parent),
    ("children", encode r.children), ("latches", encode r.latches),
    ("entries", encode (r.entries.map (edgeJSON slot))), ("exits", encode (r.exits.map (edgeJSON slot))),
    ("backedges", encode (r.backedges.map (edgeJSON slot))), ("facts", factsJSON slot f),
    ("unknownAffineAccesses", encode (missingSpans p r f)),
    ("selectedEntries", encode (coverage r s))]
  return object [("instance", encode p.decl.name), ("regions", encode regions),
    ("irreducible", encode info.irreducible), ("offers", encode (s.offers.mapIdx (offerJSON p slot s describe)))]

private def pcList (pcs : Array Nat) : String :=
  String.intercalate ", " (pcs.toList.map fun pc => s!"^{pc}")

def text (p : CheckedProc) {stored : StoredWord.Plan p} (info : Info p) (facts : Nat → Facts p) (s : Selection p stored)
    (describe : Offer p stored → Recipe) : String := Id.run do
  let slots := p.decl.slots.toArray
  let slot := fun i => (slots[i]?).elim (toString i) (·.name)
  let mut lines := #[s!"proc {p.decl.name} ({info.regions.size} natural loops)"]
  for r in info.regions do
    let f := facts r.header
    let chosen := coverage r s
    let schedule := if chosen.isEmpty then "original header" else "covered by " ++ pcList chosen
    lines := lines.push s!"  loop ^{r.header} ({location p r.header}), {r.members.size} sites, latches {pcList r.latches}, {schedule}"
    if let some t := f.trip then
      lines := lines.push s!"    {name t.kind} trip at ^{t.test}, %{slot t.counter} {relationName t.relation} {argName slot t.limit}, step {t.step}"
    else lines := lines.push "    trip count unknown"
    if !f.accesses.isEmpty then lines := lines.push ("    affine accesses " ++ pcList (f.accesses.map (·.pc)))
    let missing := missingSpans p r f
    unless missing.isEmpty do lines := lines.push ("    unknown affine address at " ++ pcList missing)
    for k in r.exits do
      let bindings := k.arguments.map fun (dst,src) => SSA.valueName slot dst ++ " <- " ++ SSA.valueName slot src
      lines := lines.push s!"    {SSA.edgeName k.edge} -> ^{k.target}{if bindings.isEmpty then "" else " (" ++ String.intercalate ", " bindings ++ ")"}"
  for h : i in [:s.offers.size] do
    let o := s.offers[i]
    let recipe := describe o
    let rank := if recipe.dimensions.isEmpty then "" else s!" (rank {recipe.dimensions.size})"
    let q := s.quotes[i]!
    lines := lines.push s!"  {name (s.dispositionAt i)} {recipe.label}{rank} at ^{o.entry}, group saving {q.groupSaving}, setup {q.setup}, break-even {q.breakEven}, growth {q.growthBytes} bytes"
    for guard in recipe.guards.getD [] do lines := lines.push s!"    guard {guard}"
    if let some (_,spans) := recipe.preflight then
      lines := lines.push s!"    one entry preflight covers {spans.size} checked accesses. On failure the shared body checks each access."
      for span in spans do
        let edges := (spanEdges p span).map fun k => s!"{SSA.edgeName k.edge} -> ^{k.target}"
        lines := lines.push s!"      ^{span.pc} {spanAccess p span} {slot span.view}, {String.intercalate ", " edges}"
  for cycle in info.irreducible do lines := lines.push ("  irreducible CFG " ++ pcList cycle)
  return String.intercalate "\n" lines.toList

end Vive.Core.Loops.Report
