-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Selection
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.Core.Optimize.Loops.Affine.Projection
import Vive.Core.ByteLayout
import Vive.Core.SSA.Print
import Vive.JsonOutput

/-! Read-only projections of the region facts and alternatives consumed by a backend. -/
namespace Vive.Core.Loops.Report

open Vive.JsonOutput (encode object)

private def dispositionName : Disposition → String
  | .selected => "selected" | .unavailable => "unavailable"
  | .cost => "cost" | .budget => "budget" | .overlap => "overlap"

private def tripName : TripKind → String
  | .exact => "exact" | .upper => "upper"

private def barrierName : Barrier → String
  | .external => "external" | .allocation => "allocation" | .release => "release"
  | .ownership => "ownership" | .fpEnvironment => "fpEnvironment"
  | .fault => "fault" | .divergence => "divergence"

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

private def location (p : CheckedProc) (pc : Nat) :=
  (p.decl.body[pc]?.map (·.location)).getD p.decl.location

private def operation (p : CheckedProc) (pc : Nat) :=
  (p.decl.body[pc]?.map fun line => String.intercalate " " line.words).getD ""

def siteJSON (p : CheckedProc) (pc : Nat) (reason : String) (kind : Option String := none) :=
  object (kind.toList.map (fun k => ("kind",encode k)) ++ [
    ("pc",encode pc), ("location",encode (location p pc)), ("operation",encode (operation p pc)),
    ("reason",encode reason)])

def siteText (p : CheckedProc) (pc : Nat) (reason : String) :=
  s!"{reason} at ^{pc} ({location p pc}, {operation p pc})"

private def slotNames (slot : Nat → String) (bits : Nat) : List String := Id.run do
  let mut bits := bits
  let mut slots := []
  while bits > 0 do
    let i := bits.log2
    slots := slot i :: slots
    bits := bits ^^^ (1 <<< i)
  return slots

private def footprintJSON (slot : Nat → String) (f : Footprint) := object [
  ("reads",encode (slotNames slot f.reads)), ("writes",encode (slotNames slot f.writes)),
  ("descriptorChanges",encode (slotNames slot f.descriptors)),
  ("allocation",encode f.allocation), ("release",encode f.release),
  ("ownership",encode f.ownership), ("fpEnvironment",encode f.fpEnvironment), ("external",encode f.external)]

private def effectsJSON (p : CheckedProc) (slot : Nat → String) (e : RegionEffects) := object [
  ("during",footprintJSON slot e.footprint), ("continuing",footprintJSON slot e.continuing),
  ("barrier",encode (e.barrier.map fun (pc,b) => siteJSON p pc b.describe (barrierName b)))]

private def footprintText (slot : Nat → String) (f : Footprint) :=
  let masks := [("reads",f.reads), ("writes",f.writes), ("changes descriptors of",f.descriptors)]
  let memory := masks.filterMap fun (action,bits) =>
    if bits == 0 then none else some (action ++ " " ++ String.intercalate ", " (slotNames slot bits))
  let events := [(f.allocation,"allocation"), (f.release,"release"), (f.ownership,"ownership transfer"),
    (f.fpEnvironment,"floating-point environment"), (f.external,"external effects")]
  let parts := memory ++ events.filterMap fun (enabled,label) => if enabled then some label else none
  if parts.isEmpty then "none" else String.intercalate " · " parts

private def spanAccess (p : CheckedProc) (s : Span) : String :=
  if s.writes p then "write" else "read"

private def spanLayout (p : CheckedProc) (s : Span) : Option String :=
  match p.code[s.pc]! with
  | .step (.byteLoad _ _ _ layout) .. | .step (.octetLoad _ _ _ layout) ..
  | .step (.byteStore _ _ _ layout) .. => some layout.spelling
  | .step (.store ..) .. | .step (.load ..) .. => some "word"
  | _ => none

private def spanFields (p : CheckedProc) (slot : Nat → String) (s : Span) := [
  ("pc", encode s.pc), ("location", encode (location p s.pc)), ("access", encode (spanAccess p s)),
  ("layout", encode (spanLayout p s)), ("view", encode (slot s.view)), ("width", encode s.width),
  ("base", encode (argName slot s.base)), ("scale", encode s.scale),
  ("offset", encode s.offset), ("step", encode s.step)]

private def factsJSON {p : CheckedProc} (slot : Nat → String) (facts : Facts p) : JsonOutput.Value :=
  let trip := facts.trip.map fun t => object [
    ("test", encode t.test), ("counter", encode (slot t.counter)), ("step", encode t.step),
    ("phase", encode t.phase), ("comparison", encode (relationName t.relation)),
    ("limit", encode (argName slot t.limit)), ("kind", encode (tripName t.kind)),
    ("postTest", encode t.postTest), ("body", encode t.body), ("exit", encode t.exit)]
  let recurrences := facts.recurrences.map fun r => object [
    ("value", encode (SSA.valueName slot r.value)), ("step", encode r.step),
    ("initial", encode (r.initial.map fun (e,v) => (SSA.edgeName e, SSA.valueName slot v)))]
  let e := facts.effects.get
  let spans := facts.accesses.map fun s => object (("stableExtent",encode (e.stableExtent s.view)) :: spanFields p slot s)
  object [("trip", encode trip), ("recurrences", encode recurrences), ("spans", encode spans),
    ("effects", effectsJSON p slot e)]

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

/-- The chosen profile decides whether a proof may rely on admitted loans. -/
structure LaneOutput where
  stores : Lanes.Stores
  samplePeriod : Option Nat
  compactionWidth : Option Nat
  rules : List (Lanes.Span × Lanes.SeparationRule)

def LaneOutput.ofPlan (v : Lanes.Plan p) (admitted : Bool) : List LaneOutput :=
  v.body.stores.toList.zipIdx.map fun (stores,i) =>
    ⟨stores, v.samplePeriod?, v.compactionWidth?, v.separationRules admitted i⟩

private def streamFields (slot : Nat → String) (s : Lanes.Span) :=
  let base := s.base.map fun o =>
    o.resolve (fun c => (slot c.axis,c.scale,c.divisor)) fun v => (slot v ++ ".len",1,1)
  [("view",encode (slot s.view)), ("cursor",encode (slot s.cursor)), ("base",encode (base.map (·.1))),
   ("baseScale",encode (base.map (·.2.1))), ("baseDivisor",encode (base.map (·.2.2))),
   ("scale",encode s.scale), ("divisor",encode s.divisor), ("offset",encode s.offset)]

private def ruleFields (rule : Lanes.SeparationRule) :=
  let label := match rule with
    | .disjointViews => "disjointViews" | .admittedLoans => "admittedLoans"
    | .sameLane => "sameLane" | .forwardOnly => "forwardOnly"
    | .disjointPlanes _ => "disjointPlanes" | .planePrefix _ => "planePrefix"
    | .disjointPrefix => "disjointPrefix" | .identicalOrDisjointPrefix => "identicalOrDisjointPrefix"
    | .disjointGroup => "disjointGroup" | .identicalOrDisjointGroup => "identicalOrDisjointGroup"
  let bounds := match rule with
    | .disjointPlanes n | .planePrefix n => [("maxIterations",encode n)]
    | _ => []
  ("rule",encode label) :: bounds

private def LaneOutput.json (o : LaneOutput) (slot : Nat → String) :=
  let w := o.stores.window
  let stage := o.compactionWidth.toList.map fun n => ("stagedLanes", encode n)
  object (streamFields slot w.first ++ stage ++
    [("width",encode w.width), ("independentWrites",encode w.independentWrites),
     ("samplePeriod",encode o.samplePeriod),
     ("fields",encode (o.stores.fields.map fun (s,_) =>
       object [("offset",encode s.offset), ("layout",encode s.layout.spelling)])),
     ("separation",encode (o.rules.map fun (s,rule) =>
       object (streamFields slot s ++ [("layout",encode s.layout.spelling)] ++ ruleFields rule)))])

def laneWindow (slot : Nat → String) (s : Lanes.Span) (width := s.layout.bytes)
    (arg := argName slot) :=
  s!"{slot s.view}[{s.indexExpr arg (some "lane")}, {width} byte(s)]"

def LaneOutput.guards (o : LaneOutput) (slot : Nat → String) : List String :=
  let w := o.stores.window
  o.rules.filterMap fun (src,rule) => do
    let requirement ← match rule with
      | .disjointPrefix => some "disjoint byte envelopes across the fitted prefix"
      | .identicalOrDisjointPrefix => some "identical or disjoint windows across the fitted prefix"
      | .disjointGroup => some "disjoint byte envelopes per group"
      | .identicalOrDisjointGroup => some "identical or disjoint windows per group"
      | .planePrefix cap => some s!"at most {cap} iterations across the fitted prefix"
      | .disjointViews | .admittedLoans | .sameLane | .forwardOnly | .disjointPlanes _ => none
    return s!"parallel execution requires {requirement} for {laneWindow slot src src.layout.bytes} and {laneWindow slot w.first w.width}"

private def LaneOutput.evidence (o : LaneOutput) (slot : Nat → String) : List String := Id.run do
  let w := o.stores.window
  let mut lines := []
  if o.stores.fields.size > 1 then
    let fields := o.stores.fields.toList.map fun (s,_) => s!"{s.layout.spelling} at +{s.offset - w.first.offset}"
    lines := [s!"    writes {laneWindow slot w.first w.width} in field order ({String.intercalate ", " fields})"]
  if let some period := o.samplePeriod then lines := lines ++ [s!"    groups {period} iterations per sampling period"]
  if let some width := o.compactionWidth then lines := lines ++ [s!"    stages {width} iterations per commit"]
  let proofs := o.rules.filterMap fun (src,rule) => do
    let evidence ← match rule with
      | .disjointViews => some "disjoint by backing analysis"
      | .admittedLoans => some "disjoint by admitted byte loans"
      | .sameLane => some "share a record isolated from neighboring iterations"
      | .forwardOnly => some "compact forward with staged writes"
      | .disjointPlanes cap => some s!"stay disjoint for up to {cap} iterations"
      | .disjointPrefix | .identicalOrDisjointPrefix | .disjointGroup | .identicalOrDisjointGroup | .planePrefix _ => none
    return s!"    {slot src.view} and {slot w.first.view} {evidence}"
  return lines ++ proofs

structure Recipe where
  label : String
  guards : Option (List String) := none
  dimensions : Array Affine.Dimension := #[]
  preflight : Option (Nat × Array Span) := none
  tiling : Option Nat := none
  shuffleTile : Bool := false
  laneOutputs : List LaneOutput := []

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
  | .ordered (.counted _ variants) =>
    return [("variants", encode (variants.map fun v => object [
      ("tripTest",encode v.trip.test),
      ("spans",encode (v.spans.map fun s => object (spanFields p slot s))),
      ("wordTests",encode (v.arithmetic.tests.toList.mergeSort (· < ·))),
      ("fittedArithmetic",encode ((v.arithmetic.facts.toList.mergeSort (fun a b => a.1 < b.1)).map fun (pc,b) =>
        let kind := match b.kind with | .high => "highZero" | .aboveBase => "aboveBase" | .aboveLap => "aboveLap"
        object [("kind",encode kind),("pc",encode pc),("span",encode b.field),("unit",encode b.unit)]))]))]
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
      object (spanFields p slot span ++ [("edges",encode ((spanEdges p span).map (edgeJSON slot)))])))])
  let output := match recipe.laneOutputs with
    | [] => []
    | [out] => [("laneOutput",out.json slot)]
    | outs => [("laneOutputs",encode (outs.map (·.json slot)))]
  object (regionContract slot o ++ output ++ domain ++ preflight ++ tiling ++ [("entry", encode o.entry), ("location", encode (location p o.entry)),
    ("kind", encode o.kind.name), ("index", encode o.profileIndex), ("recipe", encode recipe.label),
    ("members", encode o.members),
    ("targets", encode (["c"] : List String)), ("disposition", encode (dispositionName (selection.dispositionAt i))),
    ("guards", encode recipe.guards), ("cost", costJSON o.cost selection.quotes[i]!)])

/-- Associate each choice with its source once. An outer schedule can cover a
    child or a sibling loop even though its own entry is in a different region. -/
private def coverage (r : Region) (s : Selection p stored) : Array Nat :=
  (s.coveringEntry? r.header).toArray

private def missingSpans (p : CheckedProc) (f : Facts p) : Array Nat :=
  f.foldAccesses #[] fun out pc _ known => if known then out else out.push pc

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

def json (p : CheckedProc) {stored : StoredWord.Plan p} (info : Info p) (facts : Array (Facts p)) (s : Selection p stored)
    (describe : Array Slot → Offer p stored → Recipe) : JsonOutput.Value := Id.run do
  let slots := p.decl.slots.toArray
  let slot := SSA.slotName slots
  let describe := describe slots
  let regions := info.regions.zipWith (fun r f => object [
    ("header", encode r.header), ("location", encode (location p r.header)),
    ("members", encode r.members), ("parent", encode r.parent),
    ("children", encode r.children), ("latches", encode r.latches),
    ("entries", encode (r.entries.map (edgeJSON slot))), ("exits", encode (r.exits.map (edgeJSON slot))),
    ("backedges", encode (r.backedges.map (edgeJSON slot))), ("facts", factsJSON slot f),
    ("unknownAffineAccesses", encode (missingSpans p f)),
    ("selectedEntries", encode (coverage r s))]) facts
  return object [("instance", encode p.decl.name), ("regions", encode regions),
    ("irreducible", encode info.irreducible), ("offers", encode (s.offers.mapIdx (offerJSON p slot s describe)))]

private def pcList (pcs : Array Nat) : String :=
  String.intercalate ", " (pcs.toList.map fun pc => s!"^{pc}")

def text (p : CheckedProc) {stored : StoredWord.Plan p} (info : Info p) (facts : Array (Facts p)) (s : Selection p stored)
    (describe : Array Slot → Offer p stored → Recipe) : String := Id.run do
  let slots := p.decl.slots.toArray
  let slot := SSA.slotName slots
  let describe := describe slots
  let mut lines := #[s!"proc {p.decl.name} ({info.regions.size} natural loops)"]
  for r in info.regions, f in facts do
    let chosen := coverage r s
    let schedule := if chosen.isEmpty then "original header" else "covered by " ++ pcList chosen
    lines := lines.push s!"  loop ^{r.header} ({location p r.header}), {r.size} sites, latches {pcList r.latches}, {schedule}"
    if let some t := f.trip then
      lines := lines.push s!"    {tripName t.kind} trip at ^{t.test}, %{slot t.counter} {relationName t.relation} {argName slot t.limit}, step {t.step}"
    else lines := lines.push "    trip count unknown"
    let e := f.effects.get
    unless e.footprint == {} do lines := lines.push ("    possible effects " ++ footprintText slot e.footprint)
    if e.continuing != e.footprint then
      lines := lines.push ("    continuing edges " ++ footprintText slot e.continuing)
    if let some (pc,b) := e.barrier then lines := lines.push ("    ordering barrier " ++ siteText p pc b.describe)
    if !f.accesses.isEmpty then lines := lines.push ("    affine accesses " ++ pcList (f.accesses.map (·.pc)))
    let missing := missingSpans p f
    unless missing.isEmpty do lines := lines.push ("    no affine span before specialization at " ++ pcList missing)
    for k in r.exits do
      let bindings := k.arguments.map fun (dst,src) => SSA.valueName slot dst ++ " <- " ++ SSA.valueName slot src
      lines := lines.push s!"    {SSA.edgeName k.edge} -> ^{k.target}{if bindings.isEmpty then "" else " (" ++ String.intercalate ", " bindings ++ ")"}"
  for h : i in [:s.offers.size] do
    let o := s.offers[i]
    let recipe := describe o
    let rank := if recipe.dimensions.isEmpty then "" else s!" (rank {recipe.dimensions.size})"
    let q := s.quotes[i]!
    lines := lines.push s!"  {dispositionName (s.dispositionAt i)} {recipe.label}{rank} at ^{o.entry}, group saving {q.groupSaving}, setup {q.setup}, break-even {q.breakEven}, growth {q.growthBytes} bytes"
    lines := lines ++ (recipe.laneOutputs.flatMap (·.evidence slot)).eraseDups.toArray
    for guard in recipe.guards.getD [] do lines := lines.push s!"    guard {guard}"
    if let some (_,spans) := recipe.preflight then
      lines := lines.push s!"    one entry preflight covers {spans.size} checked accesses. On failure the shared body checks each access."
      for span in spans do
        let edges := (spanEdges p span).map fun k => s!"{SSA.edgeName k.edge} -> ^{k.target}"
        lines := lines.push s!"      ^{span.pc} {spanAccess p span} {slot span.view}, {String.intercalate ", " edges}"
  for cycle in info.irreducible do lines := lines.push ("  irreducible CFG " ++ pcList cycle)
  return String.intercalate "\n" lines.toList

end Vive.Core.Loops.Report
