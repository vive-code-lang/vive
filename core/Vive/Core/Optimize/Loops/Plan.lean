-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Recipes
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Channels
import Vive.Core.Optimize.Loops.Affine
import Vive.Core.Optimize.Loops.Storage
import Vive.Core.Optimize.Loops.EntrySpan

namespace Vive.Core.Loops

/-- All candidate payloads refer to this one final checked procedure. The
    original graph provides the fallback for every version and every target. -/
structure Plans (p : CheckedProc) (stored : StoredWord.Plan p) extends Recipes p stored where
  info : Info p
  facts : Array (Facts p)
  entryBounds : Std.HashSet Nat
  storage : Storage.Plan p
  ordered : Array (Ordered.Plan p)
  sharedSpans : Array Ordered.Counted
  lanes : Array (Lanes.Plan p)
  affine : Array (Affine.Plan p)
  channels : Array Channels.Plan
  offers : Array Offer
  sourceInstructions : Nat
  policies : Policies := {}
  affineAssessments : Thunk (Array Affine.Assessment)

private def knownLaps (f : Facts p) : Option Nat := do
  let trip ← f.trip
  let .lit limit := trip.limit | none
  let rec ← f.recurrences.find? (·.home == trip.counter)
  let (_, .literal first) ← rec.initial.head? | none
  guard (rec.initial.all fun (_,v) => v == .literal first)
  trip.count? first.toNat limit.toNat

private def preflightWork (c : Ordered.Counted) : Work :=
  {arithmetic := c.spans.size * 2 + c.motion.items.size, branches := c.spans.size + c.guards.length + 1}

private def orderedOffer (plan : Ordered.Plan p) (index : Nat) (trips : Option Nat)
    (proved : Nat → Bool) : Offer := Id.run do
  let r := plan.region
  let cost : Cost := match plan with
    | .elements _ m =>
      let direct := m.identity || m.zeroIdentity
      let group := if direct then max 1 (16 / m.input.bytes) else 1
      {scalar := Work.region p r.members
       grouped := {loads := 1, stores := 1, calls := if direct then 0 else 1}
       entry := {branches := 4, arithmetic := 2}, lanes := group, trips
       addedInstructions := r.members.size}
    | .counted _ variants => Id.run do
      let mut best : Cost := {scalar := {}, trips}
      let mut setup : Work := {}
      for v in variants do
        let elided := v.spans.countP fun s => !proved s.pc
        let bulk := v.bulk.isSome
        let scalar : Work := {branches := elided, arithmetic := v.motion.items.size +
          (if v.trip.step.natAbs == 1 then 0 else 1)}
        let c : Cost := {scalar := if bulk then Work.region p r.members else scalar
                         grouped := if bulk then {loads := 1, stores := 1} else {}
                         lanes := if bulk then 8 else 1, trips}
        if c.quote.score > best.quote.score then best := c
        setup := setup + {arithmetic := v.spans.size * 2, branches := v.spans.size}
      return {best with entry := setup, dispatch := {branches := variants.size, calls := variants.size}, addedInstructions := r.members.size * variants.size}
    | .motion _ m =>
      let work : Work := {arithmetic := m.items.size}
      {scalar := work, entry := work, trips, addedInstructions := m.items.size}
  let targets := match plan with
    | .elements .. => [Target.c]
    | .counted _ variants => if variants.any (·.bulk.isSome) then [.c] else [.c,.rust]
    | .motion .. => [.c,.rust]
  return ⟨r.header,.ordered,r.members,targets,cost,index⟩

private def lanesOffer (plan : Lanes.Plan p) (r : Region) (index : Nat) (trips : Option Nat) : Offer := Id.run do
  let targets := if plan.supportsRust then [.c,.rust] else [.c]
  let mut group : Work := {stores := if plan.body.store.isSome then 1 else 0,
                            branches := plan.body.tests.size, arithmetic := plan.reductions.size}
  for term in plan.body.terms do
    group := group + match term with
      | .read _ => {loads := 1}
      | .extent _ => {}
      | .scalar (.ofWord ..) | .scalar (.convert ..) => {conversions := 1}
      | _ => {arithmetic := 1}
  let source := Work.region p r.members
  -- Charge the scalar helper arithmetic once. Loads and stores already occur
  -- in the source row. A scalar call boundary is included in source.calls.
  let scalar := source + {arithmetic := if source.calls == 0 then 0 else group.arithmetic - source.arithmetic,
                          conversions := group.conversions}
  -- Grouped guards reduce independent lane predicates to a single decision
  -- before any writes commit. A register-wide boolean reduction is part of
  -- the success path as well as the price of replaying a failing group.
  let width := plan.groupWidth
  group := group.times ((width + plan.vectorWidth - 1) / plan.vectorWidth)
  if !plan.body.tests.isEmpty then
    group := group + {arithmetic := Nat.log2 width, branches := 1}
  let cost : Cost := {scalar, grouped := group, lanes := width, trips, expandedInstructions := plan.expandedInstructions
                      entry := {branches := plan.spans.length+1, arithmetic := plan.spans.length*2}
                      recovery := if plan.body.tests.isEmpty then {} else scalar.times width
                      addedInstructions := group.units + plan.spans.length}
  return ⟨r.header,.lanes,r.members,targets,cost,index⟩

private def affineOffer (plan : Affine.Plan p) (index : Nat) (t : Affine.TileTarget := {}) : Offer :=
  let targets := if plan.supportsRust then [.c,.rust] else [.c]
  let traffic := plan.stages.foldl (fun w s => s.accesses.foldl (fun w a =>
    w + (if a.write then {stores := 1} else {loads := 1} : Work)) w) {}
  let r := plan.toRegion
  let width := if plan.kind == .interchange then t.lineBytes else plan.blockSize
  let group := if plan.kind == .tile then width * width else width
  let (rows,cols) := match plan.kind with
    | .interchange => (width,1)
    | .tile => (width,width)
    | _ => (1,width)
  let transfer := max 1 ((t.lineBytes + t.vectorBytes - 1) / t.vectorBytes)
  -- Adjacent column tiles continue the same output streams. Count lines
  -- over a band spanning at least one line, then amortize them over one
  -- group. Charging every small tile for cold output lines hides reuse.
  let (before,after) := match plan.kind,r.transposeElement? with
    | .tile,some bytes =>
      let line := (t.lineBytes+bytes-1) / bytes
      let band := max width (((line+width-1) / width) * width)
      let rounded := fun n => (n+band-1) / band
      (rounded (transfer * r.lineTransfers 1 band t * group),
       rounded (transfer * r.lineTransfers rows band t * width))
    | _,_ => (transfer * r.lineTransfers 1 group t, transfer * r.lineTransfers rows cols t)
  let source := plan.stages.foldl (fun w s => w + Work.region p s.body) {}
  let groupWork := {source with branches := source.branches - traffic.loads - traffic.stores}
  let known := do
    let .lit rows := plan.rows | none
    let .lit cols := plan.columns | none
    return rows.toNat * cols.toNat
  let cost : Cost := {scalar := source + {branches := 1}, scalarGroup := {loads := before},
                      grouped := groupWork.times group + {branches := 1, loads := after},
                      lanes := group, entry := {branches := plan.disjoint.length+plan.constants.length+1}
                      trips := known, addedInstructions := plan.members.size}
  ⟨plan.entry,.affine,plan.members,targets,cost,index⟩

/-- Price the checked layout operation we actually hand to the backend.
    Every eight-lane tile has eight reads, three stages of eight interleaves
    and eight writes. The two edge strips copy their remaining points. -/
private def transposeOffer? (a : Affine.Plan p) (o : Offer) : Option Offer := do
  let .lit rows := a.rows | none
  let .lit cols := a.columns | none
  let _ ← a.transposeCopy?
  let n := rows.toNat
  let m := cols.toNat
  let area := n*m
  let blocks := (n/8) * (m/8)
  let tile : Work := {loads := 8, stores := 8, arithmetic := 24, branches := 1}
  let edge : Work := {loads := 1, stores := 1, arithmetic := 2, branches := 1}
  let work := tile.times blocks + edge.times (area - 64*blocks)
  return {o with cost := {o.cost with grouped := work, scalarGroup := {}, lanes := max 1 area}}

structure Analysis (p : CheckedProc) where
  info : Info p
  definitions : Definitions p
  facts : Array (Facts p)
  ordinary : Array (Thunk (Facts p))
  entryBounds : Std.HashSet Nat
  words : Std.HashMap Nat (List (Nat × UInt64))

/-- Original-path proofs precede versioning and costing. Only the unguarded
    facts may remove a source check outside a selected version. -/
def analyze (p : CheckedProc) (info : Info p) (effects : EffectPlan) (gaps : GapPlan.Plan p)
    (inputWords : Region → List (Nat × UInt64)) (proved : Nat → Bool) : Analysis p := Id.run do
  if info.regions.isEmpty then return ⟨info,{},#[],#[],{},{}⟩
  let defs := Definitions.build p
  let context := Thunk.mk fun _ => EntrySpan.prepare p effects gaps
  let mut facts := #[]
  let mut ordinary := #[]
  let mut entryBounds : Std.HashSet Nat := {}
  let mut words := {}
  for r in info.regions do
    let constants := inputWords r
    unless constants.isEmpty do words := words.insert r.header constants
    let f := defs.facts r constants
    facts := facts.push f
    let source := Thunk.mk fun _ => if f.guards.isEmpty then f else defs.facts r
    ordinary := ordinary.push source
    if f.accesses.any (!proved ·.pc) then
      for pc in EntrySpan.covered context r source.get (fun pc => proved pc || entryBounds.contains pc) do
        entryBounds := entryBounds.insert pc
  return ⟨info,defs,facts,ordinary,entryBounds,words⟩

def plan (graph : Checked) (p : CheckedProc) {stored : StoredWord.Plan p}
    (analysis : Analysis p) (recipes : Recipes p stored)
    (effects : EffectPlan) (storage : Thunk Storage.Prepared)
    (proved : Nat → Bool) : Plans p stored := Id.run do
  let ⟨info,defs,facts,ordinary,entryBounds,words⟩ := analysis
  let inputWords := fun (r : Region) => words.getD r.header []
  let mut ordered := #[]
  let mut sharedSpans := #[]
  let mut lanes := #[]
  let mut offers := recipes.alternatives info
  unless info.regions.isEmpty do
    for r in info.regions, f in facts, source in ordinary do
      let known := knownLaps f
      if let some candidate := Ordered.select graph effects p r f defs source then
        offers := offers.push (orderedOffer candidate ordered.size known proved)
        if let some span := candidate.sharedSpan? proved then
          let checks := span.spans.size
          -- Both versions test the same unresolved endpoints. A shared
          -- body adds a fit predicate at each access and keeps one call site.
          let cost : Cost := {scalar := {branches := checks}, entry := preflightWork span,
                              trips := known, addedInstructions := 1 + (checks : Int)}
          offers := offers.push ⟨r.header,.span,r.members,[.c],cost,sharedSpans.size⟩
          sharedSpans := sharedSpans.push span
        ordered := ordered.push candidate
      if let some candidate := Lanes.plan? effects p r f (inputWords r) then
        offers := offers.push (lanesOffer candidate r lanes.size known)
        lanes := lanes.push candidate
  ordered := Ordered.withBackings p effects ordered
  lanes := Lanes.withBackings p effects lanes
  let affine := if info.regions.isEmpty then #[] else Affine.select graph p info facts effects inputWords
  for h : i in [:affine.size] do offers := offers.push (affineOffer affine[i] i)
  let channels := Channels.select effects p info
  for h : i in [:channels.size] do
    let c := channels[i]
    let work : Work := {loads := c.body.reads.size, stores := 1, arithmetic := c.body.terms.size - c.body.reads.size}
    let count := 128 / c.bits
    let cost : Cost := {scalar := work + {calls := 1, branches := 2 + c.body.reads.size}, grouped := work + {branches := 1, conversions := c.body.reads.size + 1},
                        expandedInstructions := c.expandedInstructions, entry := {branches := 4 + c.body.reads.size}, lanes := count,
                        addedInstructions := 2 * work.units + 4}
    offers := offers.push ⟨c.region.header,.channels,c.region.members,[.c],cost,i⟩
  let storagePlan := if !info.regions.isEmpty && p.code.any (fun i => i matches .step (.borrowCell ..) ..)
    then Storage.select storage.get p else {}
  return {
    toRecipes := recipes, info, facts, entryBounds, storage := storagePlan, ordered, sharedSpans, lanes, affine, channels, offers
    sourceInstructions := if offers.isEmpty then p.code.size else Work.procedure p
    affineAssessments := Thunk.mk fun _ => Affine.assess p info facts effects inputWords }

def select (plans : Plans p stored) (target : Target) (goal : Goal)
    (extras : Array Offer := #[]) (available : Offer → Bool := fun _ => true) : Selection :=
  let offers := plans.offers ++ extras
  let policy := if target == .c then plans.policies.c else plans.policies.rust
  if offers.isEmpty then {} else
  let tileTarget := policy.tileTarget
  let priced := if tileTarget.isNone && policy.laneWidths.isEmpty && (target != .c || plans.affine.isEmpty) then offers else Id.run do
    let geometry := tileTarget.getD {}
    let mut out := #[]
    for o in offers do
      if o.kind == .affine then
        if let some a := plans.affine[o.index]? then
          let offer := if tileTarget.isSome then affineOffer (a.forTarget geometry) o.index geometry
            else if target == .c then (transposeOffer? a o).getD o else o
          out := out.push offer
          continue
      if o.kind == .lanes && (geometry.vectorBytes != (default : Affine.TileTarget).vectorBytes || !policy.laneWidths.isEmpty) then
        if let some a := plans.lanes[o.index]? then
          if let some r := plans.info.regions.find? (·.header == o.entry) then
            let natural := a.withBatch geometry.vectorBytes none
            let widths := if a.fittedMap || a.fittedReduction then [natural.vectorWidth] else
              (natural.vectorWidth :: policy.laneWidths.map (fun n => (natural.withBatch geometry.vectorBytes (some n)).groupWidth)).eraseDups
            for width in widths do
              let batch := natural.withBatch geometry.vectorBytes (some width)
              out := out.push (lanesOffer batch r o.index o.cost.trips)
            continue
      out := out.push o
    return out
  let chosen := choose plans.info.ranks target goal priced available policy.prices
    policy.growthBytes (some plans.sourceInstructions) policy.histories
  {chosen with tileTarget}

private def payloadAt? (s : Selection) (pc : Nat) (kind : Kind) (payloads : Array α) : Option α := do
  let o ← s.offerAt? pc
  guard (o.kind == kind)
  payloads[o.index]?

def Plans.orderedAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .ordered plans.ordered

def Plans.sharedSpanAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .span plans.sharedSpans

def Plans.lanesAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  (payloadAt? s pc .lanes plans.lanes).bind fun a => do
    let o ← s.offerAt? pc
    return a.withBatch (s.tileTarget.getD {}).vectorBytes (some o.cost.lanes)

def Plans.affineAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  (payloadAt? s pc .affine plans.affine).map fun a => s.tileTarget.elim a a.forTarget

def Plans.channelsAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .channels plans.channels

end Vive.Core.Loops
