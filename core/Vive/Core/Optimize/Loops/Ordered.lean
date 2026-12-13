-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Arithmetic
import Vive.Core.Optimize.Loops.Motion
import Vive.Core.Optimize.Loops.Bulk
import Vive.Core.Optimize.Loops.FieldRanges
import Vive.Core.Optimize.Loops.Elements
import Vive.Core.Optimize.Loops.Ordered.Plan
import Vive.Core.Optimize.Elision.Stream

/-! Propose, check and select schedules for loops that preserve the scalar order. -/
namespace Vive.Core.Loops.Ordered

private def Window.stream (view start slope step width : Nat) : Window :=
  ⟨view, start + width - step, slope + step⟩

private def Window.union (a b : Window) : Window :=
  ⟨a.view, max a.fixed b.fixed, max a.rate b.rate⟩

private def window? (counter : Nat) (s : Span) (base : Option Linear) : Option Window := do
  guard (s.scale ≥ 0 && s.offset ≥ 0 && s.step ≥ 0)
  -- A bare cursor with an unknown origin already measures a byte interval.
  -- Keep its start and count together. A scaled or shifted address benefits
  -- from a window that also discharges the address arithmetic.
  guard (base.isSome || s.scale != 1 || s.offset != 0)
  -- When the span follows a unit-step counter, its absolute index is
  -- bounded by the limit. Use the field offset at index zero.
  let base ← if s.base == .reg counter && s.scale == s.step then some (⟨none,0,0⟩ : Linear) else base
  let start := s.scale.toNat * base.offset.toNat + s.offset.toNat
  let w := Window.stream s.view start (s.scale.toNat * base.scale.toNat) s.step.toNat s.width
  guard (w.rate < UInt64.size && w.fixed < UInt64.size)
  return w

private def preflight (defs : Definitions p) (r : Region) (trip : Trip) (spans : Array Span) : Preflight := Id.run do
  unless trip.UnitAscent do
    return {separate := spans}
  let bases := defs.entryBases r trip.limit spans
  let mut result : Preflight := {}
  let mut positions : Std.HashMap Nat Nat := {}
  for s in spans, i in [:spans.size] do
    if let some w := window? trip.counter s (bases[i]?).join then
      if let some k := positions[w.view]? then
        result := {result with windows := result.windows.modify k (·.union w)}
      else
        positions := positions.insert w.view result.windows.size
        result := {result with windows := result.windows.push w}
    else result := {result with separate := result.separate.push s}
  return result

private def Window.includes (w part : Window) :=
  w.view == part.view && part.fixed ≤ w.fixed && part.rate ≤ w.rate &&
  w.fixed < UInt64.size && w.rate < UInt64.size

/-- Check the actual guard emitted for this stream. A separate span must
    match exactly. A merged window can be larger, never smaller. -/
private def Preflight.covers (fit : Preflight) (t : Trip) (s : Span) (base : Option Linear) :=
  fit.separate.contains s ||
    (decide t.UnitAscent && (window? t.counter s base).any (fun part => fit.windows.any (·.includes part)))

/-- Check proposed stream guards against the final loop, without relying on
    branch decisions supplied to the scheduler. Bulk lowering also consumes
    source and destination streams directly, so recheck their identities. -/
def Counted.validates (c : Counted) (defs : Definitions p) (r : Region) : Bool := Id.run do
  if c.spans.isEmpty && c.bulk.isNone then return true
  let f := defs.facts r c.guards
  unless f.trip == some c.trip do return false
  let derived := deferredIndex fun _ => Arithmetic.translated p r f c.trip
  let bases := if c.fit.windows.isEmpty then #[] else defs.entryBases r c.trip.limit c.spans
  for s in c.spans, i in [:c.spans.size] do
    unless spanAt? f.accesses s.pc == some s || spanAt? derived.get s.pc == some s do return false
    unless f.effects.get.stableExtent s.view && c.fit.covers c.trip s (bases[i]?).join do return false
  if let some b := c.bulk then
    unless bulk? p r f c.trip c.spans c.arithmetic.highZero == some {b with disjoint := false} do return false
  return true

private theorem Bulk.covered_backing (b : Bulk) :
    (b.withBackings origins header).coveredBy spans = b.coveredBy spans := by
  unfold withBackings
  dsimp only [Id.run,bind,pure,Id.instMonad]
  repeat' first | rfl | split

/-- Each field has a separate gate or belongs to its view's merged window.
    Check the margins together so the entire loop shares one predecessor search. -/
private def Counted.coverage? (c : Counted) (p : CheckedProc) (r : Region)
    (entry : (facts : Optimizer.Elision.Row) → Option (PLift (Optimizer.Elision.AtEntry p r.header (members r) facts))) :
    Option (PLift (∀ s ∈ c.spans.toList, c.fit.protects p r c.trip s)) := do
  if same : c.fit.separate = c.spans then return ⟨fun _ mem => .inl (same ▸ mem)⟩
  let separate := c.fit.separate.toList
  let needed := c.spans.toList.filter fun s => decide (s ∉ separate)
  let windows := c.fit.windows.toList
  let margin := fun s => (windows.find? (·.eligible c.trip s)).map (·.margin c.trip s)
  let facts := needed.filterMap margin
  if complete : facts.length = needed.length then
    let proof ← entry (facts.filter (!·.obvious))
    return ⟨by
      intro s mem
      by_cases own : s ∈ separate
      · exact .inl own
      · have requested : s ∈ needed := List.mem_filter.mpr ⟨mem,decide_eq_true own⟩
        have hit := List.filterMap_length_eq_length.mp complete s requested
        obtain ⟨g,made⟩ := Option.isSome_iff_exists.mp hit
        obtain ⟨w,found,rfl⟩ := Option.map_eq_some'.mp made
        have eligible := List.find?_some found
        refine .inr ⟨w,List.mem_of_find?_eq_some found,eligible,?_⟩
        by_cases obvious : (w.margin c.trip s).obvious
        · exact .inl (by simpa using obvious)
        · apply proof.down.member
          exact List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨s,requested,made⟩,by simpa using obvious⟩⟩
  none

/-- A merged gate may depend on an entry constant. If that constant
    cannot be proved, test the actual stream endpoints instead. -/
private def individual (p : CheckedProc) (r : Region) (c : Counted) (requires : List CallFrame.Claim)
    (ok : Optimizer.Elision.Stream.Certified p r.header (members r) c.trip c.guards c.spans.toList
      (Optimizer.Elision.Stream.frame requires) c.arithmetic.facts.toList)
    (contiguous : c.bulk.all (Bulk.coveredBy c.spans)) (literals : c.parameters) : Approved p r :=
  ⟨{c with fit := {separate := c.spans}},requires,ok,fun _ member => .inl member,contiguous,literals⟩

/-- Retain only the concrete formals and outcomes that can carry one
    of the indexed descriptors to another instruction in this loop. -/
private def Counted.claims (c : Counted) (p : CheckedProc) (r : Region)
    (local_ : Thunk CallFrame.Plan) : List CallFrame.Claim := Id.run do
  let mut claims := []
  for pc in r.members do
    let .step (.call name _ args _) yes no := p.code[pc]! | continue
    for (slot,formal) in args.zipIdx do
      unless c.spans.any (·.view == slot) do continue
      for (next,ok) in [(yes,true),(no,false)] do
        let key := (name,formal,ok)
        if r.contains next && local_.get.contains key then claims := key :: claims
  return claims.eraseDups

private def Counted.check? (p : CheckedProc) (r : Region) (c : Counted)
    (local_ : Thunk CallFrame.Plan := Thunk.mk fun _ => {}) : Option (Approved p r) := do
  if valid : c.bulk.all (Bulk.coveredBy c.spans) ∧ c.parameters then
    let inside := members r
    let accept := fun (claims : List CallFrame.Claim) => do
      let ok ← Optimizer.Elision.Stream.validate p r.header inside c.trip c.guards c.spans.toList
        (Optimizer.Elision.Stream.frame claims) c.arithmetic.facts.toList
      if let some covered := c.coverage? p r (Optimizer.Elision.verifyEntry p r.header inside) then
        return Approved.mk c claims ok.down covered.down valid.1 valid.2
      return individual p r c claims ok.down valid.1 valid.2
    if let some raw := accept [] then return raw
    let claims := c.claims p r local_
    if !claims.isEmpty then return ← accept claims
  none

def Counted.approve? (p : CheckedProc) (r : Region) (c : Counted)
    (local_ : Thunk CallFrame.Plan := Thunk.mk fun _ => {}) : Option (Approved p r) := do
  if let some ready := c.check? p r local_ then return ready
  let facts := c.arithmetic.facts
  guard (!facts.isEmpty)
  -- A failed operand equation must not discard an independently
  -- certified rule or the original access preflight.
  -- A bulk lap may depend on the high words we are dropping.
  let retry := fun retained => ({c with arithmetic.facts := retained, bulk := none} : Counted).check? p r local_
  let sums := facts.filter fun _ f => f.kind != .high
  if !sums.isEmpty && sums.size < facts.size then
    if let some ready := retry sums then return ready
    if let some ready := retry (facts.filter fun _ f => f.kind == .high) then return ready
  retry {}

def Plan.validated? (plan : Plan p) (defs : Thunk (Definitions p)) : Option (Plan p) := do
  match plan with
  | .counted r candidates =>
    let accepted := candidates.filter (·.validates defs.get r)
    guard (!accepted.isEmpty)
    return .counted r accepted
  | .shared r c =>
    guard (c.validates defs.get r)
    return plan
  | _ => return plan

/-- An entry preflight can remove checks while retaining the original loop
    body. Keeping one call site lets the native compiler inline the same
    helper on fitted and short inputs. All external entries refresh the fit. -/
def Plan.sharedSpan? (plan : Plan p) : Option (Plan p) := do
  let .counted r #[c] := plan | none
  guard (c.trip.step.natAbs == 1 && c.bulk.isNone && c.motion.items.isEmpty && c.arithmetic.tests.isEmpty && c.arithmetic.facts.isEmpty)
  guard (r.entries.all (·.target == r.header) &&
    r.members.any fun pc => p.code[pc]! matches .step (.call ..) ..)
  guard (!c.spans.isEmpty && c.spans.all fun s =>
    s.scale == 1 && s.offset == 0 &&
      (Optimizer.Access.atInstr p.code[s.pc]!).any (·.index == s.base))
  let inside := members r
  if safe : Optimizer.Elision.Stream.SingleEntry p r.header inside ∧
      c.spans.toList.all (fun s => inside.contains s.pc) then
    return .shared r ⟨individual p r c.toCounted c.requires c.projection c.contiguous c.literals,safe.1,safe.2⟩
  none

private def counted? (p : CheckedProc) (r : Region) (f : Facts p) (defs : Definitions p) (proved : Nat → Bool)
    (ranges : Thunk SSA.WordFacts.Context) : Option Counted := do
  let trip ← f.trip
  -- A scalar lap starts at the original header. A pre-test with a prologue
  -- must execute that prologue once more before leaving the loop.
  guard (trip.postTest || trip.test == r.header)
  let occupied := p.occupiedAt r.header
  let available := fun (a : Arg) => match a with
    | .lit _ => true
    | .reg i => occupied i
  guard (occupied trip.counter && available trip.limit && f.guards.all fun g => occupied g.1)
  -- Every indexed access names a counted descriptor. A reference to an
  -- owner keeps its descriptor in the referent, outside these slot facts.
  let eligible := fun (s : Span) =>
    !(defs.slots[s.view]!.ty matches .ref _) && occupied s.view && available s.base &&
    f.effects.get.stableExtent s.view && representable s
  let spans := f.accesses.filter eligible
  let mut bulk := bulk? p r f trip spans
  -- A scalar version executes the original sites in order. Only unresolved,
  -- changing addresses need a whole-loop capacity test. An invariant address
  -- already has a single invariant predicate for native loop motion.
  -- Bulk operations need their complete footprint before the first write.
  let spans := if bulk.isSome then spans else spans.filter fun s => s.step != 0 && !proved s.pc
  let motion := Motion.select defs r f
  let mut streams := spans
  let mut arithmetic : Arithmetic.Plan := {}
  let mut fields : FieldRanges.Plan := {}
  if bulk.isNone && trip.distance?.isSome && r.entries.all (·.target == r.header) then
    let extra := Arithmetic.translated p r f trip
    -- A fixed selector can leave a single call site after specialization.
    -- A new extent test splits it in two and can prevent native inlining.
    -- With only output streams the native compiler can still form a fill.
    let splitCall := spans.isEmpty && !f.guards.isEmpty && extra.any (fun t => !t.writes p) &&
      r.members.any fun pc => p.code[pc]! matches .step (.call ..) ..
    unless splitCall do
      for s in extra do
        if eligible s && !proved s.pc then streams := streams.push s
    arithmetic := Arithmetic.select defs r streams
    if !arithmetic.facts.isEmpty then
      bulk := bulk? p r f trip streams arithmetic.highZero
    let covered := fun pc => arithmetic.taken pc || defs.decisions.contains pc
    if let some (plan,tests) := FieldRanges.select? p r ranges covered then
      fields := plan
      arithmetic := {arithmetic with tests := arithmetic.tests.union tests}
  guard (bulk.isSome || !streams.isEmpty || !motion.items.isEmpty || !arithmetic.tests.isEmpty)
  return {trip,spans := streams,fit := preflight defs r trip streams,guards := f.guards,bulk,motion,arithmetic,fields}

private def scalarRegion (p : CheckedProc) (r : Region) : Bool :=
  r.children.isEmpty && r.members.all fun pc => match p.code[pc]! with
    | .jump _ => true
    | .step op .. => !(op matches .bank .. | .protocol .. | .choice | .joinStart)
    | _ => false

/-- Separate facts true on the original path from a proposed schedule.
    Only the schedule competes for code size or a minimum trip count. -/
structure Decision (p : CheckedProc) where
  proved : Std.HashSet Nat := {}
  offer : Option (Plan p) := none

def select (program : Checked) (p : CheckedProc) (r : Region)
    (f : Facts p) (defs : Definitions p) (ordinary : Thunk (Facts p)) (proved : Nat → Bool)
    (ranges : Thunk SSA.WordFacts.Context) (descriptors : Thunk CallFrame.Plan) (trips : Option Nat) : Decision p := Id.run do
  if let some map := elements? program p r.header then return {offer := some (.elements r map)}
  match accepted : objectTransfer? p r.header with
  | some transfer =>
    -- Native compilers already unroll short fixed stores. A preflight
    -- on an indexed literal fill pays off once the whole run is known.
    let indexedFill := (transfer.destination matches .indexed ..) && (transfer.input matches .fill (.lit _))
    if !indexedFill || trips.any (· ≥ 16) then return {offer := some (.objects r transfer accepted)}
  | none => pure ()
  unless scalarRegion p r do return {}
  let motion := fun (m : Motion.Plan) => if m.items.isEmpty then none else some (Plan.motion (p := p) r m)
  if let some c := counted? p r f defs proved ranges then
    if c.bulk.isNone && c.guards.isEmpty && c.spans.isEmpty && c.fields.probes.isEmpty &&
        !c.arithmetic.bounded && c.trip.step.natAbs == 1 then
      return {proved := c.arithmetic.tests, offer := motion c.motion}
    if let some ready := c.approve? p r descriptors then return {offer := some (.counted r #[ready])}
  let mut variants := #[]
  for choice in (entryGuards p r).toList.take 4 do
    if let some c := counted? p r (defs.facts r (choice :: f.guards)) defs proved ranges then
      if let some ready := c.approve? p r descriptors then variants := variants.push ready
  if !variants.isEmpty then return {offer := some (.counted r variants)}
  return {offer := motion (Motion.select defs r ordinary.get)}

def Plan.appendViews (plan : Plan p) (views : Array Nat) : Array Nat :=
  match plan with
  | .counted _ variants => variants.foldl (init := views) fun vs c =>
    match c.bulk.bind Bulk.appendPair? with
    | some (src,dst) => (vs.push src).push dst
    | none => vs
  | _ => views

def Plan.withBacking (plan : Plan p) (origins : Backings p) : Plan p :=
  match plan with
  | .counted r variants => .counted r (variants.map fun c =>
    {c with bulk := c.bulk.map (·.withBackings origins r.header)
            contiguous := by
              cases picked : c.bulk with
              | none => simp
              | some _ => simpa [picked,Bulk.covered_backing] using c.contiguous})
  | _ => plan

end Vive.Core.Loops.Ordered
