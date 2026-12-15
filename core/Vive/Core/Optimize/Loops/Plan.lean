-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Query
import Vive.Core.Optimize.ContextCalls.Index
import Vive.Core.Optimize.Loops.Offers
import Vive.Core.Optimize.Loops.Recipes
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Channels
import Vive.Core.Optimize.Loops.Affine
import Vive.Core.Optimize.Loops.Storage
import Vive.Core.Optimize.Loops.EntrySpan

/-! Discover competing loop implementations on the checked graph and
    retain the original-path facts that apply to all of them. -/
namespace Vive.Core.Loops

private def entryProducts (context : EntrySpan.Context p) (info : Info p) (offers : Array (Offer p stored)) :
    Std.HashSet (Nat × CountedAccess.Need) := Id.run do
  let mut known := {}
  for offer in offers do
    let .fitted loop := offer.implementation | continue
    let some region := info.atHeader? loop.head | continue
    for need in loop.needs do
      let .product view width limit stride := need | continue
      if EntrySpan.coversProduct context region view width limit stride then
        known := known.insert (loop.head,need)
  return known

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

structure Analysis (p : CheckedProc) where
  info : Info p
  effects : EffectPlan
  private source : {d : Thunk (Definitions p) // d.get = Definitions.build p effects info}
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
  let source := deferredIndex fun _ => Definitions.build p effects info
  if info.regions.isEmpty then
    return ⟨info,effects,⟨source,rfl⟩,{},#[],#[],{},EntrySpan.prepare p effects gaps,{}⟩
  let defs := source.get.resolve info decisions stored
  let entry := EntrySpan.prepare p effects gaps defs.slotTable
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
  return ⟨info,effects,⟨source,rfl⟩,defs,facts,ordinary,entryBounds,entry,words⟩

/-- Every path into a short window must originate in a field smaller than
    the group. A cyclic or unknown input cannot establish that fact. -/
private def shortWindow (p : CheckedProc) (width : Nat) (view : SSA.Value) : Bool :=
  let inspect : Query.Lookup (Query.Cache SSA.Value Unit) Unit := fun v => Query.memo v do
    match v with
    | .param .. =>
      let some row := p.graph.parameter? v | return none
      for input in row.inputs do
        unless (← Query.read input).isSome do return none
      return some ()
    | .result pc slot true =>
      match p.graph.sites[pc]!.instruction with
      | .step (.object (.project d _ _ field)) .. =>
        return if slot == d.home && field.count * field.layout.size < width then some () else none
      | .step (.object (.reborrow d src)) .. | .step (.openWindow {dst := d, source := src, ..}) .. =>
        if slot == d.home then src.input?.elim (pure none) Query.read else pure none
      | _ => return none
    | _ => return none
  ((Query.run inspect Query.save (.input view .answer)).run' {}).isSome

/-- A contiguous reduction in a local field can be too short for one
    group. Preserve the ordinary lap and its individual access proofs. -/
private def shortReduction {p : CheckedProc} (f : Facts p) (plan : Lanes.Plan p) (proved : Nat → Bool) : Bool := Id.run do
  unless plan.body.stores.isEmpty && !plan.reductions.isEmpty do return false
  let #[a] := f.accesses | return false
  let #[s] := plan.body.reads | return false
  unless s.contiguous && s.view == a.view && a.step == Int.ofNat a.width && proved a.pc do return false
  let .step (.byteLoad _ view _ _) .. := p.graph.sites[a.pc]!.instruction | return false
  return view.input?.any (shortWindow p (a.width * plan.groupWidth))

/-- An internal worker can receive views smaller than a single bulk
    group. Compute the incoming sites only when that could affect cost. -/
def shortWindows (root : String) (index : Thunk ContextCalls.CallIndex) (name : String)
    (slot width : Nat) : Bool :=
  name != root && index.get.sites[name]?.any fun rows => rows.all fun site =>
    let input := site.args?.bind fun args => args[slot]?.bind SSA.Binding.input?
    input.any (shortWindow site.caller width)

def plan (graph : Checked) (p : CheckedProc) {stored : StoredWord.Plan p}
    (analysis : Analysis p) (recipes : Recipes p stored)
    (storage : Thunk Storage.Prepared) (short : String → Nat → Nat → Bool)
    (descriptors : Thunk CallFrame.Plan) (proved : Nat → Bool)
    (localWords : Region → List (Nat × UInt64) := fun _ => []) : Plans p stored := Id.run do
  let ⟨info,effects,replay,defs,facts,ordinary,entryBounds,entry,words⟩ := analysis
  let slots := defs.slotTable
  let work := deferredIndex fun _ => Work.regions p info.directOwners (info.regions.map (·.parent))
  let regionWork := fun (r : Region) => Thunk.mk fun _ => work.get[info.directOwners[r.header]!]!
  let inputWords := fun (r : Region) => words.getD r.header []
  let mut orderedCount := 0
  let mut spanCount := 0
  let retained := Thunk.mk fun _ => StoredWord.retainedBounds effects.writtenActuals p
  let selectors := Thunk.mk fun _ => Lanes.selectorIndex effects slots.get
  let mut laneCount := 0
  let mut views := #[]
  let mut offers := recipes.mapMono fun o => Id.run do
    let .move row := o.implementation | return o
    let some r := info.atHeader? o.entry | return o
    unless EntrySpan.directedMove entry r row.toScan do return o
    return {o with cost := {o.cost with scalar := (regionWork r).get}}
  let mut shortFields : Std.HashSet Nat := {}
  let mut wordTests : Std.HashSet Nat := {}
  unless info.regions.isEmpty do
    for r in info.regions, f in facts, source in ordinary do
      let known := f.knownLaps
      let ordered := Ordered.select graph p r f defs source proved entry.ranges descriptors known
      for pc in ordered.proved do wordTests := wordTests.insert pc
      let schedule := ordered.offer.bind (·.validated? replay.val)
      let priced := schedule.map fun candidate => (candidate,Offer.ordered candidate orderedCount known (regionWork r))
      if let some (candidate,offer) := priced then
        if let .counted _ #[c] := candidate then
          if let some {transfer := .fill (.byte _), destination := .view s, remainder := .done, ..} := c.bulk then
            if s.width == 1 && s.step == 1 && proved s.pc && short p.decl.name s.view offer.cost.lanes &&
                (effects.summary p.decl.name).during.stableExtent s.view then
              shortFields := shortFields.insert r.header
              continue
      let admitRows := fun counter view dst inputs bytes =>
        f.effects.get.stableExtent view && EntrySpan.coversRows entry r counter view dst inputs bytes
      -- A caller can supply different literal selectors at different calls.
      -- When no common input enabled a map, try the local words for this lap.
      let choose := fun helperSelected constants =>
        Lanes.choice? effects slots.get r f admitRows constants stored retained helperSelected
      let common := inputWords r
      let (values,candidate) :=
        if let some found := choose false common then (common,some found)
        else
          let literals := localWords r
          if literals.isEmpty then (common,none) else (literals,choose false literals)
      if let some (.inl plan) := candidate then
        if shortReduction f plan proved then
          shortFields := shortFields.insert r.header
          continue
      if let some (candidate,offer) := priced then
        offers := offers.push offer
        if let some span := candidate.sharedSpan? then
          offers := offers.push (Offer.ordered span spanCount known (regionWork r))
          spanCount := spanCount + 1
        orderedCount := orderedCount + 1
        views := candidate.appendViews views
      match candidate with
      | none =>
        let some variants := Lanes.callChoices? selectors r values choose | continue
        let some offer := Offer.callLanes? variants schedule r.members laneCount known (regionWork r) | continue
        offers := offers.push offer
        laneCount := laneCount + 1
        views := variants.arms.foldr (fun plan v => plan.backingViews v) views
      | some (.inl candidate) =>
        if keepOrdered effects candidate stored r schedule proved then continue
        if known.any (· < candidate.compactionWidth?.getD 0) then continue
        offers := offers.push (Offer.lanes candidate r.members laneCount known (regionWork r))
        laneCount := laneCount + 1
        views := candidate.backingViews views
      | some (.inr split) =>
        let some offer := Offer.splitLanes? split r.members laneCount known (regionWork r) | continue
        offers := offers.push offer
        laneCount := laneCount + 1
        views := split.arms.foldr (fun p v => p.backingViews v (split.branches.length > 1)) views
  unless views.isEmpty do
    let backing := effects.backings slots.get views
    offers := offers.map fun o => match o.implementation with
      | .ordered plan => {o with implementation := .ordered (plan.withBacking backing)}
      | .lanes plan => {o with implementation := .lanes (plan.withBacking backing)}
      | .callLanes cases => {o with implementation := .callLanes (cases.withBacking backing)}
      | .splitLanes split => {o with implementation := .splitLanes (split.withBacking backing)}
      | _ => o
  let projection : Affine.Projector p := ⟨effects,slots⟩
  let (affine,affineAssessments) := projection.project info facts inputWords
  for h : i in [:affine.size] do
    if affine[i].stages.size == 1 && shortFields.contains affine[i].entry then continue
    unless affine[i].validates info projection do continue
    let some approved := affine[i].approve? slots.get | continue
    let o := Offer.affine approved i
    offers := offers.push ((Offer.transpose? affine[i] o).getD o)
  let channels := Channels.select effects slots info
  for h : i in [:channels.size] do
    offers := offers.push (Offer.channels channels[i] i)
  let storagePlan := if !info.regions.isEmpty && p.code.any (fun i => i matches .step (.borrowCell ..) ..)
    then Storage.select storage p effects else {}
  return {
    entryProducts := entryProducts entry info recipes
    upperOnEntry? := EntrySpan.upperOnEntry? entry info
    info, facts, entryBounds, wordTests, storage := storagePlan, offers
    sourceInstructions := if offers.isEmpty then p.code.size else Work.procedure p
    affineAssessments }

end Vive.Core.Loops
