-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Recipes
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Lanes.Pitched
import Vive.Core.Optimize.Loops.Channels
import Vive.Core.Optimize.Loops.Affine
import Vive.Core.Optimize.Loops.Storage
import Vive.Core.Optimize.Loops.EntrySpan

namespace Vive.Core.Loops

/-- All candidate payloads refer to this one final checked procedure. The
    original graph provides the fallback for every version and every target. -/
structure Plans (p : CheckedProc) (stored : StoredWord.Plan p) where
  info : Info p
  facts : Array (Facts p)
  entryBounds : Std.HashSet Nat
  wordTests : Std.HashSet Nat
  storage : Storage.Plan p
  offers : Array (Offer p stored)
  peeled : Array (Offer p stored)
  sourceInstructions : Nat
  policy : Policy := {}
  affineAssessments : Thunk (Array Affine.Assessment)
  pairedReads : Std.HashSet Nat := {}
  entryProducts : Std.HashSet (Nat × CountedAccess.Need) := {}

def Plans.remainingNeeds (plans : Plans p stored) (loop : CountedAccess.Loop p stored) :=
  loop.needs.filter fun need => !plans.entryProducts.contains (loop.head,need)

private def entryProducts (context : EntrySpan.Context p) (info : Info p) (offers : Array (Offer p stored)) :
    Std.HashSet (Nat × CountedAccess.Need) := Id.run do
  let mut known := {}
  for offer in offers do
    let .lap (.fitted loop) := offer.implementation | continue
    let some region := info.atHeader? loop.head | continue
    for need in loop.needs do
      let .product view width limit stride := need | continue
      if EntrySpan.coversProduct context region view width limit stride then
        known := known.insert (loop.head,need)
  return known

private def knownLaps (f : Facts p) : Option Nat := do
  let trip ← f.trip
  let .lit limit := trip.limit | none
  let rec ← f.recurrences.find? (·.home == trip.counter)
  let (_, .literal first) ← rec.initial.head? | none
  guard (rec.initial.all fun (_,v) => v == .literal first)
  trip.count? first.toNat limit.toNat

private def preflightWork (c : Ordered.Counted) : Work :=
  {arithmetic := c.fit.size * 2 + c.motion.items.size, branches := c.fit.size + c.guards.length + 1}

private def guardSavings (v : Ordered.Counted) := v.spans.size + v.arithmetic.tests.size + v.arithmetic.facts.size
private def guardPrice (v : Ordered.Counted) := v.fit.size + v.arithmetic.bounded.toNat + v.fields.inputs.length

/-- Short copies use two endpoint transfers after a size dispatch. -/
private def shortCopy (group : Nat) : Work :=
  {loads := 2, stores := 2, branches := group.log2 + 1}

private def countedCost (variants : Array Ordered.Counted) (trips : Option Nat)
    (regionWork : Thunk Work) (size : Nat) : Cost := Id.run do
  let mut best : Cost := {scalar := {}, trips}
  let mut setup : Work := {}
  for v in variants do
    let bulk := v.bulk.isSome
    let scalar : Work := {branches := guardSavings v, arithmetic := v.motion.items.size +
      (if v.trip.step.natAbs == 1 then 0 else 1)}
    let lanes := if bulk then 8 else 1
    let tail := match v.bulk with
      | some b => if !b.complete then TailWork.original else match b.transfer with
        | .copy _ => .fixed (shortCopy lanes)
        | .fill _ => if b.destination.width == 1 then .original else .fixed {shortCopy lanes with loads := 0}
      | none => .original
    let c : Cost := {scalar := if bulk then regionWork.get else scalar
                     grouped := if bulk then {loads := 1, stores := 1} else {arithmetic := v.fields.cost}
                     tailWork := tail
                     lanes, trips}
    if c.quote.score > best.quote.score then best := c
    setup := setup + {arithmetic := v.fit.size * 2, branches := guardPrice v}
  return {best with entry := setup, dispatch := {branches := variants.size}, addedInstructions := size * variants.size}

private def orderedOffer {stored : StoredWord.Plan p} (plan : Ordered.Plan p) (index : Nat) (trips : Option Nat)
    (regionWork : Thunk Work) : Offer p stored := Id.run do
  let r := plan.region
  let elementsCost (width : Nat) (direct identity : Bool) : Cost :=
    let group := if direct then max 1 (16 / width) else 1
    {scalar := regionWork.get
     grouped := {loads := 1, stores := 1, calls := if direct then 0 else 1}
     entry := {branches := 4, arithmetic := 2}, lanes := group, trips
     tailWork := if identity && group > 1 then .fixed (shortCopy group) else .original
     addedInstructions := r.size}
  let cost : Cost := match plan with
    | .shared _ span =>
      -- Keep one call site by sharing the body and testing the fit flag at each access.
      let checks := span.spans.size
      {scalar := {branches := checks}, entry := preflightWork span, trips, addedInstructions := 1 + (checks : Int)}
    | .elements _ m => elementsCost m.input.bytes (m.identity || m.zeroIdentity) (m.identity && m.input == m.output)
    | .objects _ c _ =>
      let copy := c.input matches .copy _
      let priced := elementsCost c.shape.layout.size true copy
      if copy then priced else {priced with grouped := {stores := 1}}
    | .counted _ variants => countedCost (variants.map (·.toCounted)) trips regionWork r.size
    | .motion _ m =>
      let work : Work := {arithmetic := m.items.size}
      {scalar := work, entry := work, trips, addedInstructions := m.items.size}
  return ⟨r.header,.ordered plan,r.members,cost,index⟩

/-- Width gained by folding contiguous, directly loaded values. A field
    that needs padding or gathering still costs a full word here. -/
private def directBits? (plan : Lanes.Plan p) : Option Nat := do
  guard plan.fittedReduction
  let mut width := 64
  for r in plan.reductions do
    guard (r.op matches .band | .bor)
    let .term k := r.value | none
    let some (.read span) := plan.body.terms[k]? | none
    let bits := r.partialBits plan true
    if span.contiguous && bits ≤ 8 * span.layout.bytes then width := min width bits
  return width

/-- Preserve a preflighted scalar loop when capturing a scaled coordinate
    would only regroup its accesses or clip a resident view against itself. -/
private def retainStream (effects : EffectPlan) (p : Lanes.Plan proc) (region : Region)
    (ordered : Option (Ordered.Plan proc)) (proved : Nat → Bool) : Bool := Id.run do
  let spans := p.body.requiredSpans
  let origins := spans.foldl (fun (vs : Std.HashSet Nat) s =>
    match s.base with
    | some (.word b) => if b.scale != 1 || b.divisor != 1 then vs.insert s.view else vs
    | some (.cell ..) => if p.body.ambient then vs else vs.insert s.view
    | _ => vs) {}
  if origins.isEmpty then return false
  -- Price capture against the accesses it can improve. An unresolved
  -- lookup in a different view does not justify clipping these streams.
  let covered := fun pc => (Optimizer.Access.atInstr proc.code[pc]!).all fun a =>
    !origins.contains a.owner || proved pc
  if region.members.all covered || ordered.any (·.coversAccesses covered) then
    if p.expandedInstructions == 0 then return true
    -- Caller bounds cover its accesses. Expanding a call on a view may
    -- expose more accesses, but a scalar helper cannot introduce any.
    return region.members.all fun pc => match proc.code[pc]! with
      | .step (.call name ..) .. =>
        (effects.procedure? name).any fun f => !f.decl.args.any (·.ty.isByteView)
      | _ => true
  if p.expandedInstructions != 0 then return false
  if ordered.isSome && spans.any (·.descending) then return true
  let destinations := p.body.stores.foldl (fun (ds : Std.HashSet Nat) store =>
    ds.insert store.window.first.view) {}
  return p.body.reads.any fun r => destinations.contains r.view

/-- Prefer the whole scalar loop when it has no checks left to remove
    and grouping buys no narrower operation. A counted variant with a
    full preflight already exposes at least C's promoted arithmetic. -/
private def keepOrdered (effects : EffectPlan) (plan : Lanes.Plan p) (stored : StoredWord.Plan p) (region : Region)
    (ordered : Option (Ordered.Plan p)) (proved : Nat → Bool) : Bool := Id.run do
  if plan.packedWord?.isSome then return false
  if retainStream effects plan region ordered proved then return true
  if plan.expandedInstructions != 0 then return false
  if let #[r] := plan.reductions then
    if plan.fittedReduction && (r.op matches .least | .greatest) then
      let scalarBits := if (stored.bound? region.header r.slot).any (· < UInt32.size) then 32 else 64
      if scalarBits ≤ r.partialBits plan true then
        return Ordered.allAccesses p region proved || ordered.any (·.coversAccesses proved)
  if let some bits := directBits? plan then
    if bits < 32 then return false
    if bits == 64 && Ordered.allAccesses p region proved then return true
  else
    -- A full preflight also subsumes a single invariant presence test.
    unless plan.streams.fitsPresence && plan.reductions.isEmpty &&
        plan.transfer.isNone && !plan.body.terms.any (fun t => t matches .select ..) do return false
  return ordered.any (·.coversAccesses proved)

private def batches (count batch : Nat) := (count + batch - 1) / batch

/-- Issue at least one operation per group and per disjoint range. -/
private def accesses (count groups stride divisor size : Nat) :=
  max groups (Affine.accessRuns count stride divisor size)

private def lanesOffer {stored : StoredWord.Plan p} (plan : Lanes.Plan p) (members : Array Nat) (index : Nat) (trips : Option Nat) (regionWork : Thunk Work) : Offer p stored := Id.run do
  let spanCount := plan.spans.length
  let selections := plan.streams.choices.size * 2
  let extent := plan.mapExtent
  let entry : Work := match extent with
    | .batch _ fromZero => {branches := spanCount + 1, arithmetic := if fromZero then 0 else 2}
    | .rows _ check => if check.isNone then {} else {branches := 3, arithmetic := 4}
    | .clipped => {branches := 1, arithmetic := spanCount + 1}
    | .separate => {branches := spanCount + 1, arithmetic := spanCount * 2 + selections}
  if let some word := plan.packedWord? then
    let width := word.lanes
    let cell : Work := match word.action with
      | .fold _ => {loads := 1, arithmetic := 1}
      | .emit _ => {stores := 1}
    let complete := word.period?.isSome
    let piece := cell + {branches := 1, arithmetic := 1}
    let cost : Cost := {
      scalar := regionWork.get, grouped := piece, lanes := width, trips
      expandedInstructions := plan.expandedInstructions, entry
      tailWork := if complete then .original else .perLap piece
      -- One guard, transfer and optional combination per emitted width.
      addedInstructions := (cell.units + 1) * (if complete then 1 else 1 + width.log2) }
    return ⟨plan.header,.lanes plan,members,cost,index⟩
  if plan.transfer.isSome then
    let cost : Cost := {
      scalar := regionWork.get, grouped := {loads := 1, stores := 1}
      lanes := plan.naturalBatch, trips, expandedInstructions := plan.expandedInstructions
      entry
      addedInstructions := spanCount * 2 + plan.cursors.size + selections }
    return ⟨plan.header,.lanes plan,members,cost,index⟩
  let validating := !plan.body.tests.isEmpty && !plan.fittedMap
  let tests := if validating then plan.body.tests.size else 0
  let batch := plan.naturalBatch
  let width := match extent with
    | .batch n _ => n
    | _ => min plan.groupWidth (plan.maskWidth?.getD plan.groupWidth)
  let groups := batches width batch
  -- Charge at least one memory operation per disjoint range, even if
  -- the arithmetic fits in a single group. Count the body only once.
  let extra := fun (s : Lanes.Span) =>
    accesses width groups (min s.scale (UInt64.size - s.scale)) s.divisor s.layout.bytes - groups
  let fields := plan.body.fields
  let mut scattered : Work := {stores := fields.foldl (fun n f => n + extra f.1) 0}
  let mut group : Work := {stores := fields.size, branches := tests, arithmetic := plan.reductions.size}
  let used := plan.usedTerms validating
  for i in [:plan.body.terms.size] do
    unless used[i]! do continue
    let term := plan.body.terms[i]!
    if let .read s := term then scattered := {scattered with loads := scattered.loads + extra s}
    group := group + match term with
      | .read _ => {loads := 1}
      | .extent _ => {}
      | .scalar (.ofWord ..) | .scalar (.convert ..) => {conversions := 1}
      | _ => {arithmetic := 1}
  let source := regionWork.get
  -- Charge the scalar helper arithmetic once. Loads and stores already occur
  -- in the source row. A scalar call boundary is included in source.calls.
  let scalar := source + {arithmetic := if source.calls == 0 then 0 else group.arithmetic - source.arithmetic,
                          conversions := group.conversions}
  -- Grouped guards reduce independent lane predicates to a single decision
  -- before any writes commit. A boolean reduction across the group is part of
  -- the success path as well as the price of replaying a failing group.
  let tailWork := if extent matches .clipped | .rows .. then TailWork.perLap group else .original
  -- The complete and clipped paths each render the body. An incomplete
  -- last group in a fixed row adds one short copy.
  let copies := match extent with
    | .rows n check => (if check.isNone then 1 else 2) + (if n % batch == 0 then 0 else 1)
    | _ => 1
  group := group.times groups
  if validating then
    group := group + {arithmetic := Nat.log2 width, branches := 1}
  let cost : Cost := {scalar, grouped := group + scattered, lanes := width, trips, expandedInstructions := plan.expandedInstructions
                      entry, tailWork
                      recovery := if validating then scalar.times width else {}
                      addedInstructions := copies * group.units + spanCount + selections}
  return ⟨plan.header,.lanes plan,members,cost,index⟩

private def joinedPrice (a b : Cost) : Cost :=
  let base := if a.grouped.units ≥ b.grouped.units then a else b
  {base with
    entry := if a.entry.units ≥ b.entry.units then a.entry else b.entry
    expandedInstructions := a.expandedInstructions + b.expandedInstructions
    addedInstructions := a.addedInstructions + b.addedInstructions + 1}

private def splitOffer {stored : StoredWord.Plan p} (split : Lanes.Split p) (members : Array Nat)
    (index : Nat) (trips : Option Nat) (regionWork : Thunk Work) : Option (Offer p stored) := do
  let price := fun plan => (lanesOffer (stored := stored) plan members index trips regionWork).cost
  let keys := split.branches.map (fun (_,p) => price p)
  let fallback := price split.fallback
  -- Compare all residual bodies, including any duplicated common tail,
  -- with this loop before pricing setup under the worker's growth budget.
  if keys.length > 1 then
    guard (keys.foldl (fun n a => n + a.grouped.units) fallback.grouped.units ≤ members.size)
  let c := keys.foldr joinedPrice fallback
  let cost := {c with entry := c.entry + {branches := split.branches.length}}
  return ⟨split.fallback.header,.splitLanes split,members,cost,index⟩

/-- An alternative can run the displaced ordered schedule. Its body
    still counts against the worker's instruction budget. -/
private def callOffer {stored : StoredWord.Plan p} (choices : Lanes.CallChoices p) (fallback : Option (Ordered.Plan p))
    (members : Array Nat) (index : Nat) (trips : Option Nat) (regionWork : Thunk Work) : Option (Offer p stored) := do
  let first :: rest := choices.arms | none
  guard (rest.all (fun arm => arm.naturalBatch == first.naturalBatch))
  let price := fun plan => (lanesOffer (stored := stored) plan members index trips regionWork).cost
  -- The packed arms justify dispatch. An ordered extension adds code
  -- but processes one cell at a time, so it earns no vector savings.
  let c := rest.foldl (fun cost arm =>
    let combined := joinedPrice cost (price arm)
    if arm.storedPrefix matches some .ordered then
      {cost with addedInstructions := combined.addedInstructions,
                 expandedInstructions := combined.expandedInstructions}
    else combined) (price first)
  let other := fallback.map fun plan => (orderedOffer (stored := stored) plan index trips regionWork).cost
  let cost := {c with
    entry := c.entry + {branches := 2}
    addedInstructions := c.addedInstructions + (other.map (·.addedInstructions)).getD 0}
  return ⟨first.header,.callLanes choices,members,cost,index⟩

private def affineOffer {stored : StoredWord.Plan p} (plan : Affine.Approved p) (index : Nat) : Offer p stored :=
  let traffic := plan.stages.foldl (fun w s => s.accesses.foldl (fun w a =>
    w + (if a.write then {stores := 1} else {loads := 1} : Work)) w) {}
  let r := plan.toRegion
  let width := if plan.kind == .interchange then 8 else plan.blockSize
  let group := if plan.kind == .tile then width * width else width
  let (rows,cols) := match plan.kind with
    | .interchange => (width,1)
    | .tile => (width,width)
    | _ => (1,width)
  let before := r.accessSpans 1 group
  let after := r.accessSpans rows cols
  let source := plan.stages.foldl (fun w s => w + Work.region p s.body) {}
  let groupWork := {source with branches := source.branches - traffic.loads - traffic.stores}
  -- A tiled copy still contains row loops. Price each like an individual
  -- fitted row, with the column index folded into the memory operations.
  let issued := if plan.kind == .tile && plan.stages[0]!.copiesElement then
    plan.stages[0]!.accesses.foldl (fun w a =>
      let n := rows * accesses cols (batches cols (Lanes.cellBatch a.width))
        a.address.column a.address.columnDivisor a.width
      w + (if a.write then {stores := n} else {loads := n} : Work)) {branches := rows}
    else groupWork.times group
  let known := do
    let .lit rows := plan.rows | none
    let .lit cols := plan.columns | none
    return rows.toNat * cols.toNat
  let cost : Cost := {scalar := source + {branches := 1}, scalarGroup := {loads := before},
                      grouped := issued + {branches := 1, loads := after},
                      lanes := group, entry := {branches := plan.disjoint.length+plan.constants.length+1}
                      trips := known, addedInstructions := plan.members.size}
  ⟨plan.entry,.affine plan,plan.members,cost,index⟩

/-- Price the checked layout operation we actually hand to the backend.
    Every eight-lane tile has eight reads, three stages of eight interleaves
    and eight writes. Both strips use the same fixed row mapping as a
    fitted lane copy, with one preflight for the complete rectangle. -/
private def transposeOffer? (a : Affine.Plan p) (o : Offer p stored) : Option (Offer p stored) := do
  let .lit rows := a.rows | none
  let .lit cols := a.columns | none
  let copy ← a.transposeCopy?
  let n := rows.toNat
  let m := cols.toNat
  let area := n*m
  let blocks := (n/8) * (m/8)
  let tile : Work := {loads := 8, stores := 8, arithmetic := 24, branches := 1}
  let batch := Lanes.cellBatch copy.input.width
  let fullRows := n / 8 * 8
  let edge : Work := {
    loads := area - 64*blocks
    stores := fullRows * batches (m % 8) batch + (n % 8) * batches m batch }
  let work := tile.times blocks + edge
  return {o with cost := {o.cost with grouped := work, scalarGroup := {}, lanes := max 1 area}}

structure Analysis (p : CheckedProc) where
  info : Info p
  definitions : Definitions p
  facts : Array (Facts p)
  ordinary : Array (Thunk (Facts p))
  entryBounds : Std.HashSet Nat
  entryContext : EntrySpan.Context p
  words : Std.HashMap Nat (List (Nat × UInt64))

/-- Original-path proofs precede versioning and costing. Only the unguarded
    facts may remove a source check outside a selected version. -/
def analyze (p : CheckedProc) (info : Info p) (effects : EffectPlan) (gaps : GapPlan.Plan p)
    (inputWords : Region → List (Nat × UInt64)) (proved : Nat → Bool)
    (decisions : Std.HashMap Nat Bool := {}) (stored : StoredWord.Plan p := none) : Analysis p := Id.run do
  let entry := EntrySpan.prepare p effects gaps
  if info.regions.isEmpty then return ⟨info,{},#[],#[],{},entry,{}⟩


  let defs := Definitions.build p decisions info effects stored
  let mut facts := #[]
  let mut ordinary := #[]
  let mut unchecked := #[]
  let mut words := {}
  for r in info.regions do
    let constants := inputWords r
    unless constants.isEmpty do words := words.insert r.header constants
    let f := defs.facts r constants
    facts := facts.push f
    let source := Thunk.mk fun _ => if f.guards.isEmpty then f else defs.facts r
    ordinary := ordinary.push source
    if f.accesses.any (!proved ·.pc) then unchecked := unchecked.push (r, source.get)
  let entryBounds := EntrySpan.covered entry unchecked proved
  return ⟨info,defs,facts,ordinary,entryBounds,entry,words⟩

def plan (graph : Checked) (p : CheckedProc) {stored : StoredWord.Plan p}
    (analysis : Analysis p) (recipes : Recipes p stored)
    (effects : EffectPlan) (storage : Thunk Storage.Prepared)
    (descriptors : Thunk CallFrame.Plan) (proved : Nat → Bool)
    (localWords : Region → List (Nat × UInt64) := fun _ => []) : Plans p stored := Id.run do
  let ⟨info,defs,facts,ordinary,entryBounds,entry,words⟩ := analysis
  let work := Thunk.mk fun _ => Work.regions p info.directOwners (info.regions.map fun r => (r.header,r.parent))
  let regionWork := fun (r : Region) => Thunk.mk fun _ => work.get[info.directOwners[r.header]!]!
  let inputWords := fun (r : Region) => words.getD r.header []
  let replay := Thunk.mk fun _ => Definitions.build p {} info effects
  let mut orderedCount := 0
  let mut spanCount := 0
  let retained := Thunk.mk fun _ => StoredWord.retainedBounds effects.writtenActuals p
  let selectors := Thunk.mk fun _ => Lanes.selectorIndex effects p
  let mut laneCount := 0
  let mut views := #[]
  let mut offers := recipes.offers
  let mut wordTests : Std.HashSet Nat := {}
  unless info.regions.isEmpty do
    for r in info.regions, f in facts, source in ordinary do
      let known := knownLaps f
      let ordered := Ordered.select graph p r f defs source proved entry.ranges descriptors known
      for pc in ordered.proved do wordTests := wordTests.insert pc
      let schedule := ordered.offer.bind (·.validated? replay)
      if let some candidate := schedule then
        offers := offers.push (orderedOffer candidate orderedCount known (regionWork r))
        if let some span := candidate.sharedSpan? then
          offers := offers.push (orderedOffer span spanCount known (regionWork r))
          spanCount := spanCount + 1
        orderedCount := orderedCount + 1
        views := candidate.appendViews views
      let admitRows := fun counter view dst inputs bytes =>
        f.effects.get.stableExtent view && EntrySpan.coversRows entry r counter view dst inputs bytes
      -- A caller can supply different literal selectors at different calls.
      -- When no common input enabled a map, try the local words for this lap.
      let choose := fun helperSelected constants =>
        Lanes.choice? effects p r f admitRows constants stored retained helperSelected
      let common := inputWords r
      let (values,candidate) :=
        if let some found := choose false common then (common,some found)
        else
          let literals := localWords r
          if literals.isEmpty then (common,none) else (literals,choose false literals)
      match candidate with
      | none =>
        let some variants := Lanes.callChoices? selectors p r values choose | continue
        let some offer := callOffer variants schedule r.members laneCount known (regionWork r) | continue
        offers := offers.push offer
        laneCount := laneCount + 1
        views := variants.arms.foldr (fun plan v => plan.backingViews v) views
      | some (.inl candidate) =>
        if keepOrdered effects candidate stored r schedule proved then continue
        if known.any (· < candidate.compactionWidth?.getD 0) then continue
        offers := offers.push (lanesOffer candidate r.members laneCount known (regionWork r))
        laneCount := laneCount + 1
        views := candidate.backingViews views
      | some (.inr split) =>
        let some offer := splitOffer split r.members laneCount known (regionWork r) | continue
        offers := offers.push offer
        laneCount := laneCount + 1
        views := split.arms.foldr (fun p v => p.backingViews v (split.branches.length > 1)) views
  unless views.isEmpty do
    let backing := effects.backings p views
    offers := offers.map fun o => match o.implementation with
      | .ordered plan => {o with implementation := .ordered (plan.withBacking backing)}
      | .lanes plan => {o with implementation := .lanes (plan.withBacking backing)}
      | .callLanes cases => {o with implementation := .callLanes (cases.withBacking backing)}
      | .splitLanes split => {o with implementation := .splitLanes (split.withBacking backing)}
      | _ => o
  let affine := if info.regions.isEmpty then #[] else Affine.select graph p info facts effects inputWords
  for h : i in [:affine.size] do
    unless affine[i].validates info effects do continue
    let some approved := affine[i].approve? | continue
    let o := affineOffer approved i
    offers := offers.push ((transposeOffer? affine[i] o).getD o)
  let channels := Channels.select effects p info
  for h : i in [:channels.size] do
    let c := channels[i]
    let work : Work := {loads := c.body.reads.size, stores := 1, arithmetic := c.body.terms.size - c.body.reads.size}
    let count := 128 / c.bits
    let cost : Cost := {scalar := work + {calls := 1, branches := 2 + c.body.reads.size}, grouped := work + {branches := 1, conversions := c.body.reads.size + 1},
                        expandedInstructions := c.expandedInstructions, entry := {branches := 4 + c.body.reads.size}, lanes := count,
                        addedInstructions := 2 * work.units + 4}
    offers := offers.push ⟨c.region.header,.channels c,c.region.members,cost,i⟩
  let storagePlan := if !info.regions.isEmpty && p.code.any (fun i => i matches .step (.borrowCell ..) ..)
    then Storage.select storage p effects else {}
  return {
    entryProducts := entryProducts entry info recipes.offers
    info, facts, entryBounds, wordTests, storage := storagePlan, offers, peeled := recipes.peeled
    sourceInstructions := if offers.isEmpty then p.code.size else Work.procedure p
    affineAssessments := Thunk.mk fun _ => Affine.assess p info facts effects inputWords }

structure ColumnSeries (seed : Lanes.Plan p) where
  update : Lanes.Plan p
  tile : Lanes.SeededTile seed update
  finish : Lanes.TileFinish

/-- Look only below the row header that follows a selected copy. A checked
    update can be safe across the fitted series even when its isolated
    floating-point loop has no lane offer. Require the selected final map. -/
def Plans.columns? (plans : Plans p stored) (effects : EffectPlan) (choice : Selection p stored)
    (seed : Lanes.Plan p) : Option (ColumnSeries seed) := do
  let parent ← seed.nextRows?
  guard (!choice.covered parent)
  let rows ← plans.info.atHeader? parent
  for h in rows.children do
    let update? := match choice.implementationAt? h with
      | some (.lanes plan) => some plan
      | _ => do
        let inner ← plans.info.atHeader? h
        guard (inner.members.any fun pc => p.code[pc]! matches .step (.scalar _ (.binary ..)) ..)
        let f ← plans.facts[plans.info.directOwners[h]!]?
        Lanes.compile? effects p h inner.members (Lanes.unitCursors f)
    let some update := update? | continue
    let some tile := seed.seededTile? update parent | continue
    let some last := tile.nextMap? | continue
    let some (.lanes next) := choice.implementationAt? last | continue
    let some finish := tile.finish? next | continue
    return ⟨update,tile,finish⟩
  none

/-- An ordinary nested loop can keep its checked side exits inside a C
    loop. A constant outer trip lets LLVM specialize inner bounds. Match
    only regions that already occupy a contiguous lexical interval. -/
def Plans.fixedNests (plans : Plans p stored) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for r in plans.info.regions, f in plans.facts do
    if r.children.isEmpty || !f.guards.isEmpty || (knownLaps f).getD 0 < 2 then continue
    let #[back] := r.latches | continue
    let .jump head := p.code[back]! | continue
    if head == r.header && r.size == back + 1 - head &&
        r.members[0]? == some head && r.members.back? == some back then
      out := out.push (head,back)
  return out

/-- Replace a lane offer with the concrete batch sizes requested by the profile.
    Frame and goal selection reuse these same priced recipes. -/
def Plans.candidates (plans : Plans p stored) : Array (Offer p stored) := Id.run do
  if plans.policy.laneWidths.isEmpty then return plans.offers
  let mut out := #[]
  for o in plans.offers do
    let .lanes a := o.implementation | do
      out := out.push o
      continue
    let widths := if a.transfer.isSome || a.fittedMap || a.fittedReduction then [a.naturalBatch] else
      (a.naturalBatch :: plans.policy.laneWidths.map (fun n => (a.withBatch n).groupWidth)).eraseDups
    for width in widths do
      let batch := a.withBatch width
      out := out.push (lanesOffer batch o.members o.profileIndex o.cost.trips (Thunk.mk fun _ => Work.region p o.members))
  return out

end Vive.Core.Loops
