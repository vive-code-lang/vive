-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Lanes.Terms
import Vive.Core.IR.Comparison

namespace Vive.Core.Loops.Lanes

/-- Upper bounds on lane values discharge comparisons with a constant limit. -/
def Test.acceptsUpper (test : Test) (cap : Nat) : Bool :=
  match test.takeTrue, test.cmp, test.right with
  | true, .le, .literal n => cap ≤ n.toNat
  | true, .lt, .literal n => cap < n.toNat
  | true, .eq, .literal n => cap == 0 && n == 0
  | _, _, _ => false

/-- Two contiguous fields with the same layout transfer their bytes in iteration order. -/
structure Transfer where
  source : Span
  destination : Span

/-- The fitted physical interval covers its invariant origin and an advancing
    cursor. Constant offsets can also use the space through the end of the field. -/
private def Span.fitsAddend (s : Span) (cursor addend : Value) : Bool :=
  cursor == .input s.cursor && (match addend with
    | .input home => s.base == some (.word ⟨home,1,1⟩)
    | .literal n => n.toNat ≤ s.offset + s.layout.bytes
    | _ => false)

private def Transfer.exactSum (t : Transfer) (counter : Nat) (x y : Value) : Bool :=
  let fits := fun a b => (a == .input counter && b == .literal 1) ||
    t.source.fitsAddend a b || t.destination.fitsAddend a b
  fits x y || fits y x

/-- On the selected edge, one operand must be at most their sum. -/
def Test.addends? (test : Test) (body : Body) : Option (Value × Value) := do
  let (lower,result) ← match test.cmp.edge test.takeTrue with
    | .atMost => some (test.left,test.right)
    | .atLeast => some (test.right,test.left)
    | _ => none
  let .term i := result | none
  let .binary .add x y ← body.terms[i]? | none
  guard (lower == x || lower == y)
  return (x,y)

/-- A zero high word shows that the scaled sum of two coordinates fits. -/
def Test.cellProduct? (t : Test) (body : Body) : Option (Nat × Nat × UInt64) := do
  let ⟨.eq,.term high,.literal 0,true⟩ := t | none
  let .binary .mulHi (.term sum) (.literal k) ← body.terms[high]? | none
  let .binary .add (.input a) (.input b) ← body.terms[sum]? | none
  return (a,b,k)

def Span.matchesProduct (s : Span) (test : Nat × Nat × UInt64) : Bool :=
  let (a,b,k) := test
  s.scale == k.toNat && s.divisor == 1 &&
    ((s.base == some (.cell a k) && s.cursor == b) || (s.base == some (.cell b k) && s.cursor == a))

/-- The admitted cell also bounds the unscaled index. Typed subscripts
    can check this limit before multiplying by the element width. -/
def Test.fittedProduct (t : Test) (body : Body) (spans : List Span) : Bool :=
  match t.cellProduct? body with
  | some product => spans.any (·.matchesProduct product)
  | none => match t.left with
    | .term i => match body.terms[i]? with
      | some (.binary .add (.input a) (.input b)) =>
        spans.any fun s => s.matchesProduct (a,b,s.scale.toUInt64) && t.acceptsUpper (StoredWord.wordMax / s.scale)
      | _ => false
    | _ => false

/-- The admitted address also bounds the addition that forms the
    cell index, before the checked multiply to convert it to bytes. -/
def Test.fittedCells (test : Test) (body : Body) (spans : List Span) : Bool :=
  test.fittedProduct body spans || match test.addends? body with
    | some (.input a,.input b) => spans.any fun s => s.matchesProduct (a,b,s.scale.toUInt64)
    | _ => false

/-- An input coordinate, possibly scaled by a cell width. -/
def Body.factor? (body : Body) : Value → Option Capture
  | .input slot => some ⟨slot,1,1⟩
  | .term i => match body.terms[i]? with
    | some (.binary .mul (.input slot) (.literal k))
    | some (.binary .mul (.literal k) (.input slot)) => some ⟨slot,k.toNat,1⟩
    | _ => none
  | _ => none

/-- A representable byte address bounds the sum of its two coordinates
    together, even when their separate upper bounds would overflow. -/
def Body.addressSum (body : Body) (x y : Value) (spans : List Span) : Bool :=
  match body.factor? x, body.factor? y with
  | some a, some b => spans.any fun s =>
    let step : Capture := ⟨s.cursor,s.scale,s.divisor⟩
    (s.base == some (.word a) && step == b) || (s.base == some (.word b) && step == a)
  | _, _ => false

/-- A reverse transfer clips from its first wrapped address. Only the
    other spans guarantee that the mathematical address fits. -/
def Body.fittedSpans (body : Body) : List Span :=
  body.requiredSpans.filter (!·.descending)

/-- Upper bounds rely on these forward spans fitting the clipped prefix. -/
structure ClippedBounds where
  spans : List Span
  upper : StoredWord.Bounds

@[inline] def Test.fittedMap (test : Test) (body : Body) (bounds : ClippedBounds) : Bool :=
  let cap := Value.capIn bounds.upper bounds.spans
  test.acceptsUpper (cap test.left) || (test.addends? body).any fun (x,y) => cap x + cap y < UInt64.size

def Body.clippedBounds (body : Body) : Thunk ClippedBounds :=
  deferredIndex fun _ =>
    let spans := body.fittedSpans
    ⟨spans,body.upperBounds spans⟩

/-- A fitted map can publish the entire clipped prefix. Other schedules
    check the remaining predicates before committing a group. -/
inductive MapChecks where
  | fitted
  | checked (pending : Thunk (Array Test))

@[inline] def MapChecks.isFitted : MapChecks → Bool
  | .fitted => true
  | .checked _ => false

@[inline] def MapChecks.pending : MapChecks → Array Test
  | .fitted => #[]
  | .checked tests => tests.get

/-- Width selection, entry fitting and emission ask about the same tests.
    Solve clipped bounds at most once and retain the residual predicates. -/
def Body.mapChecks (body : Body) (bounds : Thunk StoredWord.Bounds) : MapChecks :=
  let clipped := body.clippedBounds
  if !body.stores.isEmpty && !body.readsAfterStore &&
      (body.tests.all (·.fittedMap body ⟨[],bounds.get⟩) ||
        body.tests.all fun t => t.fittedMap body clipped.get || t.fittedCells body clipped.get.spans)
  then .fitted
  else .checked (Thunk.mk fun _ => body.tests.filter fun t =>
    !(t.fittedMap body ⟨[],bounds.get⟩ || t.fittedMap body clipped.get))

def Body.fittedMap (body : Body) (bounds : Thunk StoredWord.Bounds) : Bool :=
  (body.mapChecks bounds).isFitted

private def Test.fittedTransfer (test : Test) (body : Body) (bounds : StoredWord.Bounds)
    (t : Transfer) (counter : Nat) : Bool :=
  test.acceptsUpper (test.left.capIn bounds []) || match test with
    -- The literal precheck bounds the same sum as a post-add carry test.
    | ⟨.le,x,.literal limit,true⟩ => t.exactSum counter x (.literal (~~~limit))
    | _ => (test.addends? body).any fun (x,y) => t.exactSum counter x y

/-- The stored value comes from one contiguous input of the same layout. -/
def Body.copiedFields? (body : Body) : Option Transfer := do
  let (dst,.term k) ← body.singleStore? | none
  let .read src ← body.terms[k]? | none
  guard (!body.readsAfterStore && body.reads == #[src] &&
    src.layout == dst.layout && src.contiguous && dst.contiguous)
  guard (!body.terms.any Term.changesFPStatus)
  return ⟨src,dst⟩

/-- `compileLap` has resolved copies, established that each span origin
    stays fixed, and certified the unit cursors. Replaying the last fitted
    lap then reconstructs every scalar writeback from the live backing. -/
def Body.transfer? (body : Body) (counter : Nat) (reductions : Array Reduction)
    (bounds : Thunk StoredWord.Bounds) : Option Transfer := do
  guard reductions.isEmpty
  let transfer ← body.copiedFields?
  guard (body.tests.all fun test => test.fittedTransfer body bounds.get transfer counter)
  return transfer

end Vive.Core.Loops.Lanes
