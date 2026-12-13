-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import Vive.Core.Optimize.Loops.Lanes.Access
import Vive.Core.Optimize.Loops.Lanes.Combine
import Vive.Core.IR.Operands
import Vive.Core.StoredWord.Scalar
import Vive.IEEE.Ambient.Integer

/-! Terms for one loop iteration are in evaluation order. A value names
a literal, a slot at the loop header or an earlier term. Range analysis
walks forward, while demand travels back from observable results. -/
namespace Vive.Core.Loops.Lanes

inductive Value where
  | literal (word : UInt64)
  | input (slot : Nat)
  | term (index : Nat)
  deriving DecidableEq, Inhabited, Repr

def Value.arg? : Value → Option Arg
  | .input i => some (.reg i)
  | .literal n => some (.lit n)
  | _ => none

def Value.literal? : Value → Option UInt64
  | .literal k => some k
  | _ => none

/-- Match a known operand on either side of a commutative operation. -/
@[inline] def Value.other? (known left right : Value) : Option Value :=
  if left == known then some right else if right == known then some left else none

structure Test where
  cmp : Cmp
  left : Value
  right : Value
  takeTrue : Bool
  deriving Inhabited, Repr

def Test.constant? (test : Test) : Option Bool := do
  if test.left == test.right then return test.cmp.eval 0 0 == test.takeTrue
  let .literal x := test.left | none
  let .literal y := test.right | none
  return test.cmp.eval x y == test.takeTrue

def Test.ordinalZero (t : Test) (i : Nat) : Bool :=
  t.cmp == .eq && ((t.left == .input i && t.right == .literal 0) ||
    (t.right == .input i && t.left == .literal 0))

def Test.isMinimum (test : Test) (yes no : Value) : Bool :=
  match test.cmp with
  | .eq => false
  | .lt | .le =>
    if test.takeTrue then yes == test.left && no == test.right
    else yes == test.right && no == test.left

def Test.extremum? (test : Test) (yes no : Value) : Option Combine :=
  if test.isMinimum yes no then some .least
  else if test.isMinimum no yes then some .greatest
  else none

/-- Either a compiler-generated table or a typed table live at the loop header. -/
inductive ImageSource where
  | worker (name : String)
  | cells (slot : Nat)
  deriving DecidableEq, Inhabited, Repr

inductive Term where
  | read (span : Span)
  | imageRead (source : ImageSource) (count : Nat) (dst : IntRep) (index : Value)
  | gather (view : Nat) (layout : ByteLayout) (index : Value)
  | scalar (op : ScalarOp Value Value)
  | fromInt32 (p : IEEE.Precision) (signed : Bool) (arg : Value)
  | trunc (p : IEEE.Precision) (kind : IEEE.Ambient.IntKind) (arg : Value)
  | extent (view : Nat)
  | binary (op : Bin) (left right : Value)
  | magnitude (word : Value)
  | zeros (side : BitEnd) (word : Value)
  | select (test : Test) (yes no : Value)
  deriving Inhabited, Repr

def Term.checkedConversion (t : Term) : Bool :=
  t matches .trunc .. | .fromInt32 ..

/-- Floating arithmetic is observable even when its returned bits are dead. -/
def Term.changesFPStatus : Term → Bool
  | .scalar op => op.arithmetic
  | term => term.checkedConversion

def Term.operands : Term → List Value
  | .read _ | .extent _ => []
  | .imageRead _ _ _ i | .gather _ _ i => [i]
  | .binary _ a b => [a,b]
  | .magnitude x | .zeros _ x | .trunc _ _ x | .fromInt32 _ _ x => [x]
  | .select test a b => [test.left,test.right,a,b]
  | .scalar op =>
    let collect := fun (v : Value) => (modify (v :: ·) : StateM (List Value) Unit)
    ((op.traverse collect collect).run []).2

def wordMagnitude (word : UInt64) : UInt64 :=
  if word ≤ 0 - word then word else 0 - word

structure Reduction where
  slot : Nat
  op : Combine
  value : Value
  deriving Repr

/-- Typed fields in source order. Multiple fields share one stream and their
combined footprint fits inside its stride. -/
structure Stores where
  window : RecordWindow
  fields : Array (Span × Value)
  covered : ∀ f ∈ fields, window.contains f.1
  independent : 1 < fields.size → window.independentWrites
  deriving Repr

def Stores.single (s : Span) (v : Value) : Stores :=
  ⟨⟨s,s,rfl⟩, #[(s,v)], by simp [RecordWindow.contains], by simp⟩

/-- Extend the last record or start a new stream, retaining publication order. -/
def Stores.add (stores : Array Stores) (s : Span) (v : Value) : Array Stores := Id.run do
  let some out := stores.back? | return #[Stores.single s v]
  if hs : out.window.first.stream = s.stream then
    let window := out.window.extend s hs
    if hi : window.independentWrites then
      let next : Stores := ⟨window, out.fields.push (s,v), by
        intro f hf
        apply RecordWindow.extend_contains
        rcases Array.mem_push.mp hf with existing | rfl
        · exact .inl (out.covered f existing)
        · exact .inr rfl, fun _ => hi⟩
      return stores.set! (stores.size - 1) next
  return stores.push (Stores.single s v)

inductive FloatMode where
  | ordinary | ambient | predicated
  deriving Inhabited, BEq, Repr

structure Body where
  terms : Array Term := #[]
  tests : Array Test := #[]
  reads : Array Span := #[]
  covered : ∀ s, .read s ∈ terms → s ∈ reads := by simp
  windows : Array Span := #[]
  stores : Array Stores := #[]
  readsAfterStore : Bool := false
  floatMode : FloatMode := .ordinary
  deriving Repr

def Body.ambient (body : Body) := body.floatMode != .ordinary

instance : Inhabited Body := ⟨{}⟩

/-- Literals and loop inputs have no defining instruction in the lane body. -/
@[inline] def Body.node? (body : Body) : Value → Option Term
  | .term i => body.terms[i]?
  | _ => none

/-- Range checks cover every load, each narrowed call argument, and the
furthest byte written in each lap. Only actual reads contribute dependencies. -/
def Body.requiredSpans (b : Body) : List Span :=
  b.reads.toList ++ b.windows.toList ++ b.stores.toList.map (·.window.last)

/-- A single output stream already holds the fields in publication order. -/
def Body.fields (b : Body) : Array (Span × Value) :=
  match b.stores with
  | #[out] => out.fields
  | stores => stores.flatMap Stores.fields

def Body.singleStore? (b : Body) : Option (Span × Value) := do
  let #[f] := b.fields | none
  return f

@[inline] def Value.markTerm (demand : α) (used : Array α) : Value → Array α
  | .term i => used.set! i demand
  | _ => used

/-- Both liveness and word width start from tests, reductions and live
    registers. The stored layout determines which bits a field observes. -/
def Body.rootTerms (body : Body) (tests : Array Test) (reductions : Array Reduction)
    (writes : Array (Nat × Value)) (stored : ByteLayout → Bool := fun _ => true) : Array Bool := Id.run do
  let mark := Value.markTerm true
  let mut roots := Array.replicate body.terms.size false
  for out in body.stores do
    for (dst,v) in out.fields do
      if stored dst.layout then roots := mark roots v
  for t in tests do roots := mark (mark roots t.left) t.right
  for r in reductions do roots := mark roots r.value
  for (_,v) in writes do roots := mark roots v
  return roots

/-- Close roots over their operands and floating effects. A substituted
    term, such as a packed carry, supplies a value without its operands. -/
def Body.closeTerms (body : Body) (roots : Array Bool) (observeFP := true)
    (substitute : Option Nat := none) : Array Bool := Id.run do
  let mut used := roots
  -- In a full lap, arithmetic can set flags even when its result is dead.
  -- During preflight, only the operands of the tests are live.
  for n in [:used.size] do
    let i := used.size - 1 - n
    if observeFP && body.terms[i]!.changesFPStatus then used := used.set! i true
    if used[i]! && substitute != some i then
      used := body.terms[i]!.operands.foldl (Value.markTerm true) used
  return used

def Body.liveTerms (body : Body) (roots : List Value) (observeFP := true) (substitute : Option Nat := none) :=
  body.closeTerms (roots.foldl (Value.markTerm true) (Array.replicate body.terms.size false)) observeFP substitute

/-- The first live read of a record and the columns used in each byte order. -/
structure RecordReads where
  first : Nat
  little : Nat := 0
  big : Nat := 0

def RecordReads.complete (reads : RecordReads) (stream : RecordStream) : Bool :=
  reads.little ||| reads.big == (1 <<< stream.fields) - 1

def Body.recordReads (body : Body) (used : Array Bool) : Std.HashMap RecordStream RecordReads := Id.run do
  let mut fields : Std.HashMap RecordStream RecordReads := {}
  for h : i in [:body.terms.size] do
    unless used[i]! do continue
    let .read src := body.terms[i] | continue
    let some (stream,col) := src.field? | continue
    let seen := fields.getD stream {first := i}
    let bit := 1 <<< col
    fields := fields.insert stream (if src.layout.bigEndian then
      {seen with big := seen.big ||| bit} else {seen with little := seen.little ||| bit})
  return fields

/-- Original word inputs are unconstrained. The existing Core word bound
transfer also applies to the acyclic lane DAG. -/
def Value.boundArg (bounds : StoredWord.Bounds) : Value → Arg
  | .literal n => .lit n
  | .input _ => .reg bounds.size
  | .term k => .reg k

/-- Unsigned conversion rounds at most to the next power of two.
    Other binary32 operations fit in 32 raw bits. -/
def scalarCap : ScalarOp S W → Nat
  | .ofInt p r _ => if r = IntDomain.word.rep then p.integerLimit 64
    else if p == .binary32 then 0xffffffff else StoredWord.wordMax
  | .convert _ .binary32 _ | .neg .binary32 _ | .sqrt .binary32 _
  | .binary .binary32 .. | .fma .binary32 .. => 0xffffffff
  | _ => StoredWord.wordMax

/-- Every active lane reaches the field at base + offset + scale × cursor. -/
def Span.cursorCap (s : Span) (slot : Nat) : Nat :=
  if s.cursor == slot && s.divisor == 1 then
    (StoredWord.wordMax - s.offset) / s.scale
  else StoredWord.wordMax

private def cursorLimit (spans : List Span) (i : Nat) : Nat :=
  spans.foldr (fun span cap => min (span.cursorCap i) cap) StoredWord.wordMax

private abbrev Limits := Std.TreeMap Nat Nat

private def recordLimit (s : Span) (table : Limits) : Limits :=
  let cap := s.cursorCap s.cursor
  if cap < table.getD s.cursor StoredWord.wordMax then table.insert s.cursor cap else table

private theorem recorded_limit (spans : List Span) (i : Nat) :
    (spans.foldr recordLimit {}).getD i StoredWord.wordMax = cursorLimit spans i ∧
      cursorLimit spans i ≤ StoredWord.wordMax := by
  induction spans with
  | nil => simp [cursorLimit]
  | cons s rest ih =>
    let table := rest.foldr recordLimit {}
    refine ⟨?_, Nat.le_trans (Nat.min_le_right ..) ih.2⟩
    change (recordLimit s table).getD i _ = min (s.cursorCap i) (cursorLimit rest i)
    have prev : table.getD i StoredWord.wordMax = cursorLimit rest i := ih.1
    simp only [recordLimit]
    by_cases same : s.cursor = i
    · subst i
      split <;> simp_all <;> omega
    · have off : s.cursorCap i = StoredWord.wordMax := by simp [Span.cursorCap, same]
      split <;> simp [Std.TreeMap.getD_insert, same, prev, off, Nat.min_eq_right ih.2]

@[inline] def Value.boundWith (bounds : StoredWord.Bounds) (limit : Nat → Nat) (v : Value) : Nat :=
  if let .input i := v then limit i else StoredWord.argBound bounds (v.boundArg bounds)

def storageBits (cap : Nat) :=
  if cap < 2^8 then 8 else if cap < 2^16 then 16 else if cap < 2^32 then 32 else 64

def Value.capIn (bounds : StoredWord.Bounds) (spans : List Span) (v : Value) : Nat :=
  v.boundWith bounds (cursorLimit spans)

@[inline] def Term.boundWith (bounds : StoredWord.Bounds) (t : Term) (limit : Nat → Nat) : Nat :=
  match t with
  | .read s => s.layout.maxValue.toNat
  | .imageRead _ _ dst _ => dst.upper.toNat
  | .gather _ l _ => l.maxValue.toNat
  | .scalar op => scalarCap op
  | .fromInt32 p false _ => p.integerLimit 32
  | .fromInt32 .binary32 true _ | .trunc _ .u32 _ => 0xffffffff
  | .fromInt32 .binary64 true _ | .extent _ | .trunc .. => StoredWord.wordMax
  | .zeros .. => 64
  | .magnitude x => x.boundWith bounds limit
  | .binary op x y => StoredWord.binaryUpper op x.literal? y.literal? (x.boundWith bounds limit) (y.boundWith bounds limit)
  | .select test yes no =>
    let a := yes.boundWith bounds limit
    let b := no.boundWith bounds limit
    if test.isMinimum yes no then min a b else max a b

def Term.upperBound (bounds : StoredWord.Bounds) (t : Term) (spans : List Span := []) : Nat :=
  t.boundWith bounds (cursorLimit spans)

def gatherExtent (bounds : StoredWord.Bounds) (layout : ByteLayout) (index : Value) : Nat :=
  StoredWord.argBound bounds (index.boundArg bounds) + layout.bytes

/-- Build the index only if a binary operand names an input. Inlining the
    thunk constructor here would repeat the fold at each lookup. -/
@[noinline] private def prepareLimits (spans : List Span) : Option (Thunk Limits) :=
  if spans.isEmpty then none else some (Thunk.mk fun _ => spans.foldr recordLimit {})

def Body.upperWith (body : Body) (limit : Nat → Nat) (prior : StoredWord.Bounds := #[]) : StoredWord.Bounds :=
  body.terms.foldl (fun bounds node => bounds.push (StoredWord.encode (node.boundWith bounds limit))) prior prior.size

def Body.upperBounds (body : Body) (spans : List Span := []) : StoredWord.Bounds :=
  let table := prepareLimits spans
  let limit i := if let some t := table then t.get.getD i StoredWord.wordMax else StoredWord.wordMax
  body.upperWith limit

/-- Indexing the fitted cursors preserves every encoded lane bound. -/
theorem Body.upperBounds_eq (body : Body) (spans : List Span) :
    body.upperBounds spans =
      body.terms.foldl (fun bounds node => bounds.push (StoredWord.encode (node.upperBound bounds spans))) #[] := by
  cases spans with
  | nil => rfl
  | cons s rest =>
    simp only [Body.upperBounds, prepareLimits, List.isEmpty, Bool.false_eq_true, ↓reduceIte,
      Thunk.get, recorded_limit]
    rfl

end Vive.Core.Loops.Lanes
