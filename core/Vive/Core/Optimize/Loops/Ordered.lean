-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Stream
import Vive.Core.Optimize.Loops.Arithmetic
import Vive.Core.Optimize.Loops.FieldRanges
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Elements
import Vive.Core.Optimize.Loops.Bulk
import Vive.Core.Optimize.Loops.Objects
import Vive.Core.Optimize.Loops.Motion

namespace Vive.Core.Loops.Ordered

deriving instance DecidableEq for Span
deriving instance BEq for Trip, Transfer, Destination, Bulk
open Optimizer.Elision (Form)

/-- All accesses in a monotone stream fit if the view has at least
    `fixed + rate * limit` elements. The lowerer tests this by division. -/
structure Window where
  view : Nat
  fixed : Nat
  rate : Nat
  deriving Inhabited

private def Window.stream (view start slope step width : Nat) : Window :=
  ⟨view, start + width - step, slope + step⟩

private def Window.union (a b : Window) : Window :=
  ⟨a.view, max a.fixed b.fixed, max a.rate b.rate⟩

/-- The same external-entry guard covers every lap, including a prefix that
    exits early. Word arithmetic can wrap only outside this fitted range. -/
theorem Window.covers (w : Window) {start slope step width limit lap extent : Nat} (inside : lap < limit)
    (fixed : start + width - step ≤ w.fixed) (rate : slope + step ≤ w.rate)
    (fits : w.fixed ≤ extent ∧ (w.rate = 0 ∨ limit ≤ (extent-w.fixed)/w.rate)) :
    start + slope*limit + step*lap + width ≤ extent := by
  have upper : w.fixed + w.rate*limit ≤ extent := by
    rcases fits with ⟨lo,zero | high⟩
    · simp [zero,lo]
    · by_cases z : w.rate = 0
      · simp [z,lo]
      · have h := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mp high
        rw [Nat.mul_comm] at h
        omega
  have next := Nat.mul_le_mul_left step (show lap + 1 ≤ limit by omega)
  have slopes := Nat.mul_le_mul_right limit rate
  simp only [Nat.add_mul] at slopes
  simp only [Nat.mul_add,Nat.mul_one] at next
  omega

/-- A span based on the counter visits the absolute sample at the
    header, so its first expression needs just the field offset. -/
theorem Window.covers_counter (w : Window) {first lap step offset width limit extent : Nat}
    (inside : first + lap < limit) (fixed : offset + width - step ≤ w.fixed) (rate : step ≤ w.rate)
    (fits : w.fixed ≤ extent ∧ (w.rate = 0 ∨ limit ≤ (extent-w.fixed)/w.rate)) :
    step * first + offset + step * lap + width ≤ extent := by
  have h := w.covers (start := offset) (slope := 0) (width := width) (step := step) inside fixed (by simpa using rate) fits
  simp only [Nat.mul_add,Nat.zero_mul,Nat.add_zero] at h
  omega

/-- This access takes one complete cell at the current loop coordinate. -/
def counterCell (counter : Nat) (s : Span) : Bool :=
  decide (s.base = .reg counter ∧ 0 < s.width ∧ s.scale = (s.width : Int) ∧
    s.step = s.scale ∧ s.offset = 0)

/-- Clipping the limit never moves the origin of a counter cell. -/
theorem counterCell_bound (s : Span) {counter first lap stop extent : Nat}
    (cell : counterCell counter s) (active : lap < stop - first)
    (fits : stop ≤ extent / s.width) :
    0 ≤ s.index first lap ∧ s.index first lap + s.width ≤ (extent : Int) := by
  obtain ⟨_,_,scale,step,offset⟩ := of_decide_eq_true cell
  have bound := Window.covers_counter ⟨s.view,0,s.width⟩ (first := first)
    (lap := lap) (step := s.width) (width := s.width) (offset := 0) (limit := stop)
    (extent := extent) (by omega) (by simp) (by simp) ⟨by simp, Or.inr fits⟩
  simp only [Span.index,step,scale,offset,← Int.natCast_mul]
  omega

structure Preflight where
  windows : Array Window := #[]
  separate : Array Span := #[]
  deriving Inhabited

def Preflight.size (f : Preflight) := f.windows.size + f.separate.size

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
  unless !trip.postTest && trip.step == 1 && trip.phase == 0 && trip.relation == .less do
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

/-- A scalar schedule retains all original operations and side exits. Its span
    proofs apply only after the entry tests and this variant's word guards. -/
structure Counted where
  trip : Trip
  spans : Array Span
  fit : Preflight
  guards : List (Nat × UInt64) := []
  bulk : Option Bulk := none
  motion : Motion.Plan := {}
  arithmetic : Arithmetic.Plan := {}
  fields : FieldRanges.Plan := {}
  deriving Inhabited

private def Window.includes (w part : Window) :=
  w.view == part.view && part.fixed ≤ w.fixed && part.rate ≤ w.rate &&
  w.fixed < UInt64.size && w.rate < UInt64.size

/-- Check the actual guard emitted for this stream. A separate span must
    match exactly. A merged window can be larger, never smaller. -/
private def Preflight.covers (fit : Preflight) (t : Trip) (s : Span) (base : Option Linear) :=
  fit.separate.contains s ||
    (!t.postTest && t.step == 1 && t.phase == 0 && t.relation == .less &&
      (window? t.counter s base).any (fun part => fit.windows.any (·.includes part)))

/-- Check proposed stream guards against the final loop, without relying on
    branch decisions supplied to the scheduler. Bulk lowering also consumes
    source and destination streams directly, so recheck their identities. -/
def Counted.validates (c : Counted) (defs : Definitions p) (r : Region) : Bool := Id.run do
  if c.spans.isEmpty && c.bulk.isNone then return true
  let f := defs.facts r c.guards
  unless f.trip == some c.trip do return false
  let spans := Std.HashMap.ofList (f.accesses.toList.map fun s => (s.pc,s))
  let derived := Thunk.mk fun _ => Std.HashMap.ofList
    ((Arithmetic.translated p r f c.trip).toList.map fun t => (t.pc,t))
  let bases := if c.fit.windows.isEmpty then #[] else defs.entryBases r c.trip.limit c.spans
  for s in c.spans, i in [:c.spans.size] do
    unless spans[s.pc]? == some s || derived.get[s.pc]? == some s do return false
    unless f.effects.get.stableExtent s.view && c.fit.covers c.trip s (bases[i]?).join do return false
  if let some b := c.bulk then
    unless bulk? p r f c.trip c.spans == some {b with disjoint := false} do return false
  return true

/-- Excluding the final iteration leaves this many elements of slack
    at the entry. The gate contributes `fixed + rate * limit`. -/
def Window.margin (w : Window) (t : Trip) (s : Span) : Form :=
  let left := (Form.literal ((w.fixed : Int) + s.step - s.offset - s.width)).plus (.arg t.limit) (w.rate - s.step)
  (left.plus (.term (.word t.counter)) s.step).plus (.arg s.base) (-s.scale)

def Window.eligible (w : Window) (t : Trip) (s : Span) :=
  decide (t.postTest = false ∧ t.phase = 0 ∧ t.step = 1 ∧ t.relation = .less ∧
    w.view = s.view ∧ 0 ≤ s.scale ∧ 0 ≤ s.step ∧ 0 ≤ s.offset)

abbrev members (r : Region) := Std.HashSet.ofList r.members.toList

def Window.protects (p : CheckedProc) (r : Region) (t : Trip) (s : Span) (w : Window) :=
  w.eligible t s && (Optimizer.Elision.verifyEntry p r.header (members r) [w.margin t s]).isSome

def Preflight.protects (fit : Preflight) (p : CheckedProc) (r : Region) (t : Trip) (s : Span) :=
  decide (s ∈ fit.separate.toList) || fit.windows.toList.any (Window.protects p r t s)

/-- The bulk renderer moves the destination width on each lap. Both
    addresses must belong to the preflight and traverse contiguous fields. -/
def Bulk.coveredBy (spans : Array Span) (b : Bulk) : Bool :=
  let covered := fun (s : Span) => decide (s ∈ spans.toList) && s.step.natAbs == b.destination.width &&
    s.width == b.destination.width
  (match b.destination with | .view d => covered d | .append _ => true) &&
    (match b.transfer with | .copy src => covered src | .fill _ => true)

private theorem Bulk.covered_backing (b : Bulk) :
    (b.withBackings origins header).coveredBy spans = b.coveredBy spans := by
  unfold withBackings
  dsimp only [Id.run,bind,pure,Id.instMonad]
  repeat' first | rfl | split

def representable (s : Span) :=
  s.scale.natAbs < UInt64.size && s.step.natAbs < UInt64.size && s.offset.natAbs < UInt64.size

def Counted.parameters (c : Counted) :=
  c.trip.step != 0 && c.trip.step.natAbs < UInt64.size && c.trip.phase.natAbs < UInt64.size &&
    c.spans.toList.all representable

structure Approved (p : CheckedProc) (r : Region) extends Counted where
  requires : List CallFrame.Claim
  projection : Optimizer.Elision.Stream.Certified p r.header (members r) trip guards spans.toList
    (Optimizer.Elision.Stream.frame requires) arithmetic.facts.toList
  coverage : spans.toList.all (fit.protects p r trip)
  contiguous : bulk.all (Bulk.coveredBy spans)
  literals : toCounted.parameters

instance : CoeOut (Approved p r) Counted := ⟨Approved.toCounted⟩

def Approved.supported (c : Approved p r) (local_ : Thunk CallFrame.Plan) :=
  c.requires.all fun k => local_.get.contains k

/-- A merged gate may depend on an entry constant. If that constant
    cannot be proved, test the actual stream endpoints instead. -/
private def individual (p : CheckedProc) (r : Region) (c : Counted) (requires : List CallFrame.Claim)
    (ok : Optimizer.Elision.Stream.Certified p r.header (members r) c.trip c.guards c.spans.toList
      (Optimizer.Elision.Stream.frame requires) c.arithmetic.facts.toList)
    (contiguous : c.bulk.all (Bulk.coveredBy c.spans)) (literals : c.parameters) : Approved p r :=
  ⟨{c with fit := {separate := c.spans}},requires,ok,by
    apply List.all_eq_true.mpr
    intro span member
    exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true member)),contiguous,literals⟩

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
    let accept := fun (claims : List CallFrame.Claim) => do
      let ok ← Optimizer.Elision.Stream.validate p r.header (members r) c.trip c.guards c.spans.toList
        (Optimizer.Elision.Stream.frame claims) c.arithmetic.facts.toList
      if covered : c.spans.toList.all (c.fit.protects p r c.trip) then
        return Approved.mk c claims ok.down covered valid.1 valid.2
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
  let retry := fun retained => ({c with arithmetic.facts := retained} : Counted).check? p r local_
  let sums := facts.filter fun _ f => f.kind != .high
  if !sums.isEmpty && sums.size < facts.size then
    if let some ready := retry sums then return ready
    if let some ready := retry (facts.filter fun _ f => f.kind == .high) then return ready
  retry {}

structure Shared (p : CheckedProc) (r : Region) extends Approved p r where
  single : Optimizer.Elision.Stream.singleEntry p r.header (members r)
  covered : spans.toList.all (fun s => (members r).contains s.pc)

instance : CoeOut (Shared p r) (Approved p r) := ⟨Shared.toApproved⟩

inductive Plan (p : CheckedProc) where
  | elements (region : Region) (map : Elements)
  | objects (region : Region) (transfer : ObjectTransfer) (accepted : objectTransfer? p region.header = some transfer)
  | counted (region : Region) (variants : Array (Approved p region))
  | shared (region : Region) (preflight : Shared p region)
  | motion (region : Region) (scratch : Motion.Plan)
  deriving Inhabited

def Plan.region : Plan p → Region
  | .objects r _ _ | .elements r _ | .counted r _ | .motion r _ | .shared r _ => r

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

def allAccesses (p : CheckedProc) (region : Region) (covered : Nat → Bool) : Bool :=
  region.members.all fun pc => (Optimizer.Access.atInstr p.code[pc]!).isNone || covered pc

/-- Does an unguarded variant hoist every unresolved indexed access? -/
def Plan.coversAccesses (plan : Plan p) (proved : Nat → Bool) : Bool :=
  match plan with
  | .counted r variants => variants.any fun v => Id.run do
    unless v.guards.isEmpty do return false
    let sites := v.spans.foldl (fun (sites : Std.HashSet Nat) span => sites.insert span.pc) {}
    return allAccesses p r fun pc => sites.contains pc || proved pc
  | _ => false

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
  if safe : Optimizer.Elision.Stream.singleEntry p r.header inside ∧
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
  let bulk := bulk? p r f trip spans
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
