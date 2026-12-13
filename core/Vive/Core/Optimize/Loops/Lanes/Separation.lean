-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

/-! Choose the physical streams for an admitted lane plan and determine
which reads must be separated from earlier writes. -/
namespace Vive.Core.Loops.Lanes

/-- A low field of an interleaved little-endian pair can use a full
    record load. Its address stays fixed while its physical extent grows. -/
def Span.paired (s : Span) : Span :=
  if h : s.offset = 0 then
    match s.layout, s.scale with
    | .u16le, 4 => { s with layout := .u32le, tailFits := by rw [h]; decide }
    | .u32le, 8 => { s with layout := .u64le, tailFits := by rw [h]; decide }
    | _, _ => s
  else s

def Plan.selects (plan : Plan p) (view : Nat) : Bool :=
  !plan.streams.choices.isEmpty && plan.streams.byView.contains view

/-- Every stream uses the same cursor and covers a complete element per lap.
    The single-prefix schedule also requires a common descriptor. -/
structure PairedMap (plan : Plan p) (sharedView : Bool := true) where
  dst : Span
  dense : ∀ s ∈ plan.spans, s.paired.contiguous ∧ s.cursor = plan.counter ∧
    s.offset = 0 ∧ (sharedView = true → s.view = dst.view) ∧ s.layout = dst.layout

/-- An unsigned 32-bit value converts to finite binary32. The conversion
    may raise inexact, so the emitter still checks the floating controls. -/
private def Plan.convertedRow (plan : Plan p) : Bool :=
  plan.fittedMap && plan.reductions.isEmpty && !plan.body.ambient && plan.body.reads.size == 1 &&
    plan.hasFloat && plan.body.terms.all fun
      | .scalar (.ofInt .binary32 ⟨false,.u64⟩ v) => plan.fitsInt32 false v
      | .scalar _ => false
      | t => !t.checkedConversion

/-- A contiguous output and complete input records of matching logical
    layout. Scalar inputs require no additional byte streams. -/
def Plan.pairedStreams? (plan : Plan p) (sharedView : Bool) : Option (PairedMap plan sharedView) := do
  let (dst,_) ← plan.body.singleStore?
  guard (dst.contiguous && plan.body.windows.isEmpty && plan.tables.isEmpty &&
    (plan.stridedMapCandidate || (!sharedView && plan.convertedRow)) &&
    plan.compactionWidth?.isNone && plan.transfer.isNone)
  if dense : ∀ s ∈ plan.spans, s.paired.contiguous ∧ s.cursor = plan.counter ∧
      s.offset = 0 ∧ (sharedView = true → s.view = dst.view) ∧ s.layout = dst.layout then
    return ⟨dst,dense⟩
  none

/-- A one-dimensional zip pays to widen a pair when the other stream
    is contiguous. A whole row nest can share bounds for any of the
    physical streams above. -/
def Plan.paired? (plan : Plan p) : Option (PairedMap plan) := do
  let reads := plan.body.reads
  let x ← reads[0]?
  let y ← reads.find? (· != x)
  guard (x.contiguous != y.contiguous && reads.all fun s => s == x || s == y)
  plan.pairedStreams? true

def PairedMap.spans (_ : PairedMap plan sharedView) : List Span := plan.spans.map Span.paired

def Span.wider (a b : Span) := if a.scale < b.scale then b else a

def PairedMap.widest (m : PairedMap plan sharedView) : Span :=
  m.spans.foldl Span.wider m.dst

inductive FieldMove where
  | paired
  | descending (transfer : Transfer)

/-- A dependency between a read stream and the record written each lap. -/
inductive SeparationRule where
  | disjointViews | admittedLoans | sameLane | forwardOnly
  | disjointPlanes (capacity : Nat) | planePrefix (capacity : Nat)
  | disjointPrefix | identicalOrDisjointPrefix | disjointGroup | identicalOrDisjointGroup
  deriving Repr

private def Plan.originsDisjoint? (plan : Plan p) (admitted : Bool) (src dst : Nat) : Option SeparationRule := do
  let x ← plan.origins[src]?
  let y ← plan.origins[dst]?
  if x.apart y || x.splitApart y then return .disjointViews
  guard (admitted && x.apartByLoan p.decl y)
  return .admittedLoans

/-- Separation of the whole views is independent of the access pattern. -/
def Plan.disjoint? (plan : Plan p) (admitted : Bool) (src dst : Nat) : Option SeparationRule := do
  guard (!plan.selects src)
  plan.originsDisjoint? admitted src dst

/-- The two possible descriptors are an independent input and the output. -/
def Plan.selectsOutput? (plan : Plan p) (admitted : Bool) (src dst : Nat) : Option ReadChoice := do
  let choice ← plan.streams.byView[src]?
  guard (choice.alternative == dst && (plan.originsDisjoint? admitted src dst).isSome)
  return choice

/-- A read and store between independent ranges may advance in opposite
    directions or retain one field of an interleaved record. -/
def Plan.fieldMove? (plan : Plan p) (admitted : Bool) : Option FieldMove := do
  let (dst,.term k) ← plan.body.singleStore? | none
  let .read src ← plan.body.terms[k]? | none
  guard (src.cursor == plan.counter && dst.cursor == plan.counter &&
    src.layout == dst.layout && !(src.contiguous && dst.contiguous))
  guard (plan.body.reads.size == 1 && plan.body.windows.isEmpty && plan.stridedMapCandidate)
  guard (plan.disjoint? admitted src.view dst.view).isSome
  if src.descending || dst.descending then return .descending ⟨src,dst⟩
  guard (src.paired.contiguous && dst.paired.contiguous)
  -- A full word per lane plus a second read stream makes preserving the
  -- neighbour expensive. A gathered input alone does not pay that cost.
  guard (dst.contiguous || dst.paired.layout.bytes < 8)
  return .paired

/-- Matching directions put the same bytes in adjacent destination cells. -/
def Plan.bulkTransfer? (plan : Plan p) (move : Option FieldMove) : Option Transfer :=
  match move with
  | some (.descending t) => if t.source.descending && t.destination.descending then some t else none
  | _ => plan.transfer

def Plan.packsFields (plan : Plan p) (admitted : Bool) : Bool :=
  plan.paired?.isSome || (plan.fieldMove? admitted matches some .paired)

def Plan.physicalSpans (plan : Plan p) (admitted : Bool) : List Span :=
  if plan.packsFields admitted then plan.spans.map Span.paired else plan.spans

/-- An arbitrary table index can depend on a store from any earlier lap.
    An ordered or same-lane stream rule does not prove separation here. -/
def Plan.tableConflicts (plan : Plan p) (admitted : Bool) (table : Nat) : List Nat :=
  plan.body.stores.toList.filterMap fun store =>
    let dst := store.window.first.view
    if (plan.disjoint? admitted table dst).isSome then none else some dst

/-- Packed stores may cross both reads and earlier stores of other laps.
    Check each pair of output streams once. -/
private def Plan.sources (plan : Plan p) (output : Nat) : List Span :=
  plan.body.reads.toList.eraseDups ++
    (plan.body.stores.extract 0 output).toList.flatMap fun out => out.fields.toList.map Prod.fst

/-- Unit streams keep their relative displacement across commit groups.
    A fitted map reads before it writes. Equal contiguous steps allow the
    same element to supply an input throughout the prefix. -/
private def Plan.dependencies (plan : Plan p) (admitted : Bool) (output : Nat) : List (Span × SeparationRule) := Id.run do
  let some stores := plan.body.stores[output]? | return []
  let dst := stores.window.first
  let pointwise := plan.fittedMap && stores.fields.size == 1
  let unitGroup := !plan.fittedMap && stores.fields.size == 1 && dst.unitByte
  let compact := plan.compactionWidth?.isSome
  let rule := fun (src : Span) => Id.run do
    if plan.selects src.view && src.sameStride dst then
      return .identicalOrDisjointPrefix
    if let some proof := plan.disjoint? admitted src.view dst.view then return proof
    if compact && dst.compacts src then return .forwardOnly
    if !plan.body.readsAfterStore && stores.window.containsInStride src then return .sameLane
    if pointwise && src.contiguousPlanes dst then
      let gap := max src.offset dst.offset - min src.offset dst.offset
      if gap == 0 then return .sameLane
      let capacity := gap / dst.scale
      if let .lit stop := plan.limit then
        if stop.toNat ≤ capacity then return .disjointPlanes capacity
      return .planePrefix capacity
    if pointwise && dst.sameStep src then return .identicalOrDisjointPrefix
    if !unitGroup || !src.unitByte then return .disjointPrefix
    if plan.body.readsAfterStore then return .disjointGroup
    return .identicalOrDisjointGroup
  let paired := plan.packsFields admitted
  return (plan.sources output).map fun s =>
    let src := if paired then s.paired else s
    (src, rule src)

/-- Ordered byte stores can run without a separation check. -/
def Plan.separationRules (plan : Plan p) (admitted : Bool) (output := 0) : List (Span × SeparationRule) :=
  if plan.needsBacking then plan.dependencies admitted output else []

/-- Grant the vectorizer independence only when the entire fitted prefix
    separates each output from every read and earlier output. -/
def Plan.independentLaps (plan : Plan p) (admitted : Bool) : Bool :=
  (List.range plan.body.stores.size).all fun i =>
    (plan.dependencies admitted i).all fun (_,rule) =>
      rule matches .disjointViews | .admittedLoans | .sameLane | .disjointPlanes _

def Plan.independentPlanes (plan : Plan p) (admitted : Bool) : Bool :=
  plan.splitsWords && plan.independentLaps admitted

end Vive.Core.Loops.Lanes
