-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Schedule
import Vive.Core.Optimize.Loops.Pricing
import Vive.Core.Optimize.Loops.Affine.Transpose

/-! Estimate scalar, grouped and recovery costs for each loop candidate. -/
namespace Vive.Core.Loops

private def guardSavings (v : Ordered.Counted) := v.spans.size + v.arithmetic.tests.size + v.arithmetic.facts.size
private def guardPrice (v : Ordered.Counted) := v.fit.size + v.arithmetic.bounded.toNat + v.fields.inputs.length

/-- Short copies use two endpoint transfers after a size dispatch. -/
private def shortCopy (group : Nat) : Work :=
  {loads := 2, stores := 2, branches := group.log2 + 1}

private def countedCost (p : CheckedProc) (r : Region) (variants : Array Ordered.Counted) (trips : Option Nat)
    (regionWork : Thunk Work) (effects : Thunk RegionEffects) : Cost := Id.run do
  let mut best : Cost := {scalar := {}, trips}
  let mut setup : Work := {}
  for v in variants do
    let bulk := v.bulk.isSome
    setup := setup + {arithmetic := v.fit.size * 2, branches := guardPrice v}
    -- A known trip can expose bounds in a helper if the fitted cursor
    -- advances through a view independent of the call.
    if !bulk && guardSavings v == 1 && v.motion.items.isEmpty && regionWork.get.calls != 0 &&
        (regionWork.get.stores != 0 || effects.get.footprint.writes != 0) then
      let some span := v.fit.separate[0]? | continue
      if trips.isNone || r.members.any (fun pc => match p.code[pc]! with
          | .step (.call _ _ args _) .. => args.contains span.view
          | _ => false) then continue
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
  return {best with entry := setup, dispatch := {branches := variants.size}, addedInstructions := r.size * variants.size}

def Offer.ordered {stored : StoredWord.Plan p} (plan : Ordered.Plan p) (index : Nat) (trips : Option Nat)
    (regionWork : Thunk Work) (effects : Thunk RegionEffects) : Offer p stored := Id.run do
  let r := plan.region
  let elementsCost (width : Nat) (direct identity : Bool) : Cost :=
    let group := if direct then max 1 (16 / width) else 1
    {scalar := regionWork.get
     grouped := {loads := 1, stores := 1, calls := if direct then 0 else 1}
     entry := {branches := 4, arithmetic := 2}, lanes := group, trips
     tailWork := if identity && group > 1 then .fixed (shortCopy group) else .original
     addedInstructions := r.size}
  let cost : Cost := match plan with
    | .elements _ m =>
      let copy := m.identity && m.input == m.output
      let cost := elementsCost m.input.bytes (m.identity || m.zeroIdentity) copy
      let arithmetic := if m.input.bytes == m.output.bytes then (m.input.bytes != 1).toNat else 2
      let entry := {cost.entry with arithmetic}
      if copy then
        -- The complete identity arm checks the spans, copies at most once and
        -- publishes the extent. Its size is independent of the scalar lap.
        {cost with entry, addedInstructions := entry.branches + entry.arithmetic + (m.source != m.destination).toNat + 1}
      else {cost with entry}
    | .objects _ c _ =>
      let price := elementsCost c.shape.layout.size true
      match c.destination with
      | .copy .. | .append _ (.copy ..) => price true
      | .append _ (.singleton _) =>
        let fill := price false
        let entry := fill.entry + {arithmetic := 1, branches := 1, loads := 1}
        {fill with grouped := {stores := 1}, entry, addedInstructions := fill.addedInstructions + 3}
      | _ => {price false with grouped := {stores := 1}}
    | .counted _ variants => countedCost p r (variants.map (·.toCounted)) trips regionWork effects
    | .motion _ m =>
      let work : Work := {arithmetic := m.items.size}
      {scalar := work, entry := work, trips, addedInstructions := m.items.size}
  return ⟨r.header,.ordered plan,r.members,cost,index⟩

private def batches (count batch : Nat) := (count + batch - 1) / batch

/-- Issue at least one operation per group and per disjoint range. -/
private def accesses (count groups stride divisor size : Nat) :=
  max groups (Affine.accessRuns count stride divisor size)

def Offer.lanes {stored : StoredWord.Plan p} (plan : Lanes.Plan p) (members : Array Nat) (index : Nat) (trips : Option Nat) (regionWork : Thunk Work) : Offer p stored := Id.run do
  let spanCount := plan.spans.length
  let selections := plan.streams.choices.size * 2
  let extent := plan.mapExtent
  let entry : Work := match extent with
    | .batch _ fromZero => {branches := spanCount + 1, arithmetic := if fromZero then 0 else 2}
    | .rows _ check => if check.isNone then {} else {branches := 3, arithmetic := 4}
    | .clipped _ => {branches := 1, arithmetic := spanCount + 1}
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
      | .scalar (.ofInt ..) | .scalar (.convert ..) => {conversions := 1}
      | _ => {arithmetic := 1}
  let source := regionWork.get
  -- Charge the scalar helper arithmetic once. Loads and stores already occur
  -- in the source row. A scalar call boundary is included in source.calls.
  let scalar := source + {arithmetic := if source.calls == 0 then 0 else group.arithmetic - source.arithmetic,
                          conversions := group.conversions}
  -- Grouped guards reduce independent lane predicates to a single decision
  -- before any writes commit. A boolean reduction across the group is part of
  -- the success path as well as the price of replaying a failing group.
  let tailWork := if extent matches .clipped _ | .rows .. then TailWork.perLap group else .original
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
                      addedInstructions := if extent matches .clipped (some _) then 0 else copies * group.units + spanCount + selections}
  return ⟨plan.header,.lanes plan,members,cost,index⟩

private def joinedPrice (a b : Cost) : Cost :=
  let base := if a.grouped.units ≥ b.grouped.units then a else b
  {base with
    entry := if a.entry.units ≥ b.entry.units then a.entry else b.entry
    expandedInstructions := a.expandedInstructions + b.expandedInstructions
    addedInstructions := a.addedInstructions + b.addedInstructions + 1}

def Offer.splitLanes? {stored : StoredWord.Plan p} (split : Lanes.Split p) (members : Array Nat)
    (index : Nat) (trips : Option Nat) (regionWork : Thunk Work) : Option (Offer p stored) := do
  let price := fun plan => (Offer.lanes (stored := stored) plan members index trips regionWork).cost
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
def Offer.callLanes? {stored : StoredWord.Plan p} (choices : Lanes.CallChoices p) (orderedGrowth : Int)
    (members : Array Nat) (index : Nat) (trips : Option Nat) (regionWork : Thunk Work) : Option (Offer p stored) := do
  let first :: rest := choices.arms | none
  guard (rest.all (fun arm => arm.naturalBatch == first.naturalBatch))
  let price := fun plan => (Offer.lanes (stored := stored) plan members index trips regionWork).cost
  -- The packed arms justify dispatch. An ordered extension adds code
  -- but processes one cell at a time, so it earns no vector savings.
  let c := rest.foldl (fun cost arm =>
    let combined := joinedPrice cost (price arm)
    if arm.storedPrefix matches some .ordered then
      {cost with addedInstructions := combined.addedInstructions,
                 expandedInstructions := combined.expandedInstructions}
    else combined) (price first)
  let cost := {c with
    entry := c.entry + {branches := 2}
    addedInstructions := c.addedInstructions + orderedGrowth}
  return ⟨first.header,.callLanes choices,members,cost,index⟩

def Offer.affine {stored : StoredWord.Plan p} (plan : Affine.Approved p) (index : Nat) : Offer p stored :=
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
def Offer.transpose? (a : Affine.Plan p) (o : Offer p stored) : Option (Offer p stored) := do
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

def Offer.channels {stored : StoredWord.Plan p} (c : Channels.Plan) (index : Nat) : Offer p stored :=
  let work : Work := {loads := c.body.reads.size, stores := 1, arithmetic := c.body.terms.size - c.body.reads.size}
  let count := 128 / c.bits
  let cost : Cost := {scalar := work + {calls := 1, branches := 2 + c.body.reads.size}, grouped := work + {branches := 1, conversions := c.body.reads.size + 1},
                      expandedInstructions := c.expandedInstructions, entry := {branches := 4 + c.body.reads.size}, lanes := count,
                      addedInstructions := 2 * work.units + 4}
  ⟨c.region.header,.channels c,c.region.members,cost,index⟩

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
      out := out.push (Offer.lanes batch o.members o.profileIndex o.cost.trips (Thunk.mk fun _ => Work.region p o.members))
  return out

end Vive.Core.Loops
