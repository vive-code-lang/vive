-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.IEEE.Ambient.Integer
import Vive.Core.SSA.WordFacts.Definitions
import Vive.Core.StoredWordPlan
import Vive.Core.IR.Operands
import Vive.Core.Optimize.Loops.Lanes.Access

namespace Vive.Core.Loops.Lanes

inductive Value where
  | literal (word : UInt64)
  | input (slot : Nat)
  | term (index : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- The strict distance guard is sufficient for all three supported source
tests, including an equality-terminated or inclusive loop. -/
theorem group_progress {start stop width lane : Nat}
    (fits : width ≤ stop - start) (active : lane < width) :
    start + lane < stop ∧ start + width ≤ stop := by omega

structure Test where
  cmp : Cmp
  left : Value
  right : Value
  takeTrue : Bool
  deriving Inhabited, Repr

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

inductive Combine where
  | add | mul | xor | bor | band | least | greatest
  deriving BEq, Repr

/-- Associative updates carried by a single binary word operation. -/
def Combine.ofBin? : Bin → Option Combine
  | .add => some .add
  | .xor => some .xor
  | .bor => some .bor
  | .band => some .band
  | _ => none

/-- Subtraction scans the additive inverses at the width of the cell.
    A packed product keeps that width throughout its shuffle network. -/
def Combine.forScan? : Bin → Option Combine
  | .sub => some .add
  | .mul => some .mul
  | op => Combine.ofBin? op

/-- Extrema use a comparison and selection in the checked program. -/
@[inline] def Combine.apply (op : Combine) (binary : Bin → α) (less greater : α) : α :=
  match op with
  | .mul => binary .mul
  | .add => binary .add | .xor => binary .xor | .bor => binary .bor | .band => binary .band
  | .least => less
  | .greatest => greater

def Combine.eval (op : Combine) (a b : UInt64) :=
  op.apply (fun bin => bin.eval a b) (if a < b then a else b) (if a < b then b else a)

def Combine.identity : Combine → UInt64
  | .mul => 1
  | .band | .least => ~~~0
  | _ => 0

def Combine.packsFlags : Combine → Bool
  | .add | .xor | .bor => true
  | .mul | .band | .least | .greatest => false

def Combine.isBitwise : Combine → Bool
  | .xor | .bor | .band => true
  | _ => false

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

private def Stores.single (s : Span) (v : Value) : Stores :=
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

private def Body.push (b : Body) (t : Term) : Body :=
  let reads := if let .read s := t then b.reads.push s else b.reads
  { b with terms := b.terms.push t, reads
           covered := by
             intro s hit
             rcases Array.mem_push.mp hit with old | rfl
             · have := b.covered s old
               cases t <;> simp [reads,this]
             · simp [reads] }

/-- Range checks cover every load, each narrowed call argument, and the
furthest byte written in each lap. Only actual reads contribute dependencies. -/
def Body.requiredSpans (b : Body) : List Span :=
  b.reads.toList ++ b.windows.toList ++ b.stores.toList.map (·.window.last)

def Body.fields (b : Body) : Array (Span × Value) := b.stores.flatMap Stores.fields

def Body.singleStore? (b : Body) : Option (Span × Value) := do
  let #[f] := b.fields | none
  return f

/-- Original word inputs are unconstrained. The existing Core word bound
transfer also applies to the acyclic lane DAG. -/
def Value.boundArg (bounds : StoredWord.Bounds) : Value → Arg
  | .literal n => .lit n
  | .input _ => .reg bounds.size
  | .term k => .reg k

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

/-- Unsigned conversion rounds at most to the next power of two.
    Other binary32 operations fit in 32 raw bits. -/
def scalarCap : ScalarOp S W → Nat
  | .ofWord p _ => p.integerLimit 64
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

def Value.literal? : Value → Option UInt64
  | .literal k => some k
  | _ => none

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

/-- A helper sees either the original view or a window of constant length
whose origin advances with the lane. -/
inductive ViewBinding where
  | whole (home : Nat)
  | slice (start : Span) (bytes : Nat) (fits : start.offset + bytes < UInt64.size)

structure Lap where
  body : Body := {}
  frame : Array (Option Value)
  views : Array (Option ViewBinding)
  cursors : Array Nat
  mapperSteps : Nat
  /-- Limits of an already inspected term prefix. Helper expansion
      appends terms and forwards this prefix with the body. -/
  limits : StoredWord.Bounds := #[]

/-- Shared work allowance for interpreting helpers or branching on a stable
    input. A split also accounts for the frame it must keep for each arm. -/
@[inline] def Lap.allowance (size : Nat) := 64 + 4 * size

def Lap.withLimits (lap : Lap) : Lap :=
  {lap with limits := lap.body.upperWith (fun _ => StoredWord.wordMax) lap.limits}

def Lap.read (lap : Lap) : Arg → Option Value
  | .lit n => some (.literal n)
  | .reg i => lap.frame[i]?.join

def Lap.bind (lap : Lap) (slot : Nat) (v : Option Value) : Lap :=
  {lap with frame := lap.frame.set! slot v}

def Test.constant? (test : Test) : Option Bool := do
  if test.left == test.right then return test.cmp.eval 0 0 == test.takeTrue
  let .literal x := test.left | none
  let .literal y := test.right | none
  return test.cmp.eval x y == test.takeTrue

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

/-- Literals and loop inputs have no defining instruction in the lane body. -/
@[inline] def Body.node? (body : Body) : Value → Option Term
  | .term i => body.terms[i]?
  | _ => none

/-- A typed cell subscript checks that the high word of
    (origin + cursor) × width is zero before reading the low address. -/
def Test.cellProduct? (t : Test) (body : Body) : Option (Nat × Nat × UInt64) := do
  let ⟨.eq,.term high,.literal 0,true⟩ := t | none
  let .binary .mulHi (.term sum) (.literal k) ← body.terms[high]? | none
  let .binary .add (.input a) (.input b) ← body.terms[sum]? | none
  return (a,b,k)

def Span.matchesProduct (s : Span) (test : Nat × Nat × UInt64) : Bool :=
  let (a,b,k) := test
  s.scale == k.toNat && s.divisor == 1 &&
    ((s.base == some (.cell a k) && s.cursor == b) || (s.base == some (.cell b k) && s.cursor == a))

def Test.fittedProduct (t : Test) (body : Body) (spans : List Span) : Bool :=
  (t.cellProduct? body).any fun product => spans.any (·.matchesProduct product)

private def Body.negates (body : Body) (value base : Value) : Bool :=
  match body.node? value with
  | some (.binary .sub (.literal 0) x) => x == base
  | _ => false

/-- The selection preserves its source unless the masked field is below
    a threshold, in which case it retains the designated bits. -/
structure LowerMask where
  field : Nat
  raw : Value
  mask : UInt64
  limit : UInt64
  keep : Value

def Body.lowerMask? (body : Body) (i : Nat) : Option LowerMask := do
  let .select ⟨.lt,.term field,.literal low,true⟩ (.term clear) raw ← body.terms[i]? | none
  let .binary .band original (.literal mask) ← body.terms[field]? | none
  let .binary .band source keep ← body.terms[clear]? | none
  guard (original == raw && source == raw)
  return ⟨field,raw,mask,low,keep⟩

/-- Clearing bits only below a lower threshold preserves an upper
    comparison on the same masked source. Reuse its original mask. -/
private def Body.beforeLowerMask? (body : Body) (test : Test) : Option Test := do
  let ⟨.lt,.literal high,.term after,_⟩ := test | none
  let .binary .band (.term filtered) (.literal mask) ← body.terms[after]? | none
  let lower ← body.lowerMask? filtered
  guard (lower.mask == mask && lower.limit ≤ high)
  return {test with right := .term lower.field}

/-- A branch on the result of a comparison can directly select its
    operands. Interpret the two literal results in the outer test. -/
private def Body.originalTest? (body : Body) (t : Test) : Option Test := do
  let .literal n := t.right | none
  let .select test (.literal a) (.literal b) ← body.node? t.left | none
  let take := t.cmp.eval a n
  guard (take != t.cmp.eval b n)
  return {test with takeTrue := if take == t.takeTrue then test.takeTrue else !test.takeTrue}

/-- A window can discard some bits while preserving the answer to a zero
    test. Ask the word domain about each arm before joining them. -/
private def Body.windowSource? (b : Body) (v : Value) : Option Value := do
  let (field,mask) := match b.node? v with
    | some (.binary .band x (.literal m)) | some (.binary .band (.literal m) x) => (x,m)
    | _ => (v,SSA.WordFacts.all)
  let .binary .shr input count ← b.node? field | none
  let .select t (.literal yes) (.literal no) ← b.node? count | none
  let known (x : Value) : SSA.WordFacts.Known :=
    match x.literal?, b.node? x with
    | some n, _ => SSA.WordFacts.literal n
    | _, some term => SSA.WordFacts.interval 0 (StoredWord.ceiling (term.upperBound #[]))
    | _, _ => {}
  let arm (taken : Bool) (shift : UInt64) :=
    let facts := SSA.WordFacts.onArm (t.cmp.edge taken) t.left t.right input
      (known t.left) (known t.right) (known input)
    facts.preservesZero shift mask
  guard (arm t.takeTrue yes && arm (!t.takeTrue) no)
  return input

def Body.zeroTest (b : Body) (t : Test) : Test :=
  match t.cmp,t.left,t.right with
  | .eq,v,.literal 0 => {t with left := (b.windowSource? v).getD v}
  | .eq,.literal 0,v => {t with right := (b.windowSource? v).getD v}
  | _,_,_ => t

private def Body.flipMask? (body : Body) (value base : Value) : Option UInt64 := do
  match ← body.node? value with
  | .scalar (.neg p x) =>
    guard (x == base)
    return 1 <<< (p.width - 1).toUInt64
  | .binary .xor x (.literal mask) =>
    guard (x == base)
    return mask
  | _ => none

private def Body.negatedCarrier? (body : Body) (base wrapped : Value) : Option (Nat × Value) := do
  let .binary .band neg (.literal mask) ← body.node? wrapped | none
  guard (body.negates neg base)
  let width ← match mask.toNat with
    | 255 => some 8
    | 65535 => some 16
    | 4294967295 => some 32
    | _ => none
  return (width,base)

/-- Identify the carrier size and operand of min(x, (-x) & mask).
    Both the signed cast and its magnitude require x to fit that carrier. -/
def Body.carrierMagnitude? (body : Body) (t : Test) (a b : Value) : Option (Nat × Value) := do
  guard (t.isMinimum a b)
  body.negatedCarrier? a b <|> body.negatedCarrier? b a

private def Body.maskedWord? (body : Body) (x : Value) : Option Value := do
  let .binary .band v (.literal 0xffffffff) ← body.node? x | none
  return v

/-- Sign extension leaves the low 32 bits unchanged. -/
private def Body.beforeExtension? (body : Body) (x : Value) : Option Value := do
  if let some (.binary (.ashr .u32) v (.literal 0)) := body.node? x then return v
  let .binary .sub v delta ← body.node? x | none
  let .binary .add high other ← body.node? delta | none
  guard (high == other)
  let .binary .band _ (.literal 0x80000000) ← body.node? high | none
  return (body.maskedWord? v).getD v

private def Body.castInput? (body : Body) (raw : Value) : Option Value := do
  let x ← body.maskedWord? raw
  return (body.beforeExtension? x).getD x

private def Body.magnitude32? (body : Body) (v : Value) : Option Value := do
  let .select t a b ← body.node? v | none
  let (32,x) ← body.carrierMagnitude? t a b | none
  body.castInput? x

-- When a cast's sign agrees with that of the original integer, dropping it
-- and then restoring the integer's sign produces the same cast.
private def Body.restoredCast? (body : Body) (t : Test) (base : Value) (yes no : UInt64) : Option Value := do
  let .binary .band cast (.literal m) ← body.node? base | none
  let .fromInt32 p true input ← body.node? cast | none
  let .binary (.ashr .u32) x (.literal 0) ← body.node? input | none
  let raw ← body.castInput? t.right
  let sign := 1 <<< (p.width - 1).toUInt64
  guard (m == sign - 1 && t.cmp == .le && t.left == .literal 0x80000000 && raw == x)
  guard (if t.takeTrue then yes == sign && no == 0 else no == sign && yes == 0)
  return cast

@[inline] private def Lap.append (lap : Lap) (term : Term) : Lap × Value :=
  ({lap with body := lap.body.push term}, .term lap.body.terms.size)

/-- Sign-extend the low 32 - shift bits using only the low dword. -/
private def Lap.signExtend (lap : Lap) (x : Value) (shift : UInt64) : Lap × Value :=
  let k := Value.literal shift
  let (lap,v) := if shift == 0 then (lap,x) else lap.append (.binary .shl x k)
  lap.append (.binary (.ashr .u32) v k)

private structure CappedDistance where
  input : Value
  origin : Value
  delta : Value
  shift : Nat
  stop : Value

private def Body.shiftedDistance? (body : Body) (value stop : Value) : Option CappedDistance := do
  let .binary .shr delta (.literal n) ← body.node? value | none
  let .binary .sub x y ← body.node? delta | none
  return ⟨x,y,delta,n.toNat % 64,stop⟩

/-- For `min((x - y) >> k, n)`, the narrow result of an underflow
    is at least `n << k` if `y + (n << k) ≤ 2^width`.
    Clamp before shifting to keep the comparison and shift narrow. -/
private def Lap.distance (lap : Lap) (term : Term) (a b : Value) : Lap × Value := Id.run do
  let some ⟨x,y,delta,count,stop⟩ := lap.body.shiftedDistance? a b <|> lap.body.shiftedDistance? b a
    | return lap.append term
  let lap := lap.withLimits
  let upper := fun v : Value => v.capIn lap.limits []
  let threshold := upper stop <<< count
  let width := storageBits (max (upper x) (upper y + threshold - 1))
  unless width < storageBits (upper delta) do return lap.append term
  let mask := Value.literal (2^width - 1).toUInt64
  let (lap, low) := lap.append (.binary .band delta mask)
  let k := Value.literal count.toUInt64
  let (lap, bound) := match stop with
    | .literal _ => (lap, Value.literal threshold.toUInt64)
    | _ => lap.append (.binary .shl stop k)
  let (lap, clipped) := lap.append (.select ⟨.lt,low,bound,true⟩ low bound)
  return lap.append (.binary .shr clipped k)

/-- Add one symbolic operation. Constant and identity copies retain
    their source value and need no node in the lane program. -/
def Lap.value (lap : Lap) (node : Term) : Lap × Value := Id.run do
  let mut term := node
  match node with
  | .scalar (.ofWord p mag) =>
    if let some x := lap.body.magnitude32? mag then
      -- Fixed arithmetic rounds to nearest. The two signed casts are
      -- symmetric under negation and have the same inexact flag.
      let (lap,sx) := lap.signExtend x 0
      let (lap,cast) := lap.append (.fromInt32 p true sx)
      let sign := 1 <<< (p.width - 1).toUInt64
      return lap.append (.binary .band cast (.literal (sign - 1)))
  | .binary op (.literal x) (.literal y) => return (lap, .literal (op.eval x y))
  | .binary .shl shifted (.literal k) =>
    if let some (.binary .shr x (.literal count)) := lap.body.node? shifted then
      if k == count then
        return lap.append (.binary .band x (.literal ((~~~0) <<< k)))
  | .binary (.ashr .u64) shifted (.literal k) =>
    -- A field sign-extended through the high 32 bits of a word also
    -- sign-extends through a dword after moving both shifts down by 32.
    if let some (.binary .shl x (.literal count)) := lap.body.node? shifted then
      if k == count && 32 ≤ k && k < 64 then
        return lap.signExtend x (k - 32)
  | .select t yes no =>
    if yes == no then return (lap, yes)
    if let some taken := t.constant? then return (lap, if taken then yes else no)
    let t := lap.body.zeroTest ((lap.body.originalTest? t).getD t)
    -- Factor the common word out of a conditional bit flip.
    let flip := if let some m := lap.body.flipMask? yes no then some (no,m,(0 : UInt64))
                else (lap.body.flipMask? no yes).map fun m => (yes,0,m)
    if let some (base,yesMask,noMask) := flip then
      if let some cast := lap.body.restoredCast? t base yesMask noMask then return (lap,cast)
      let (lap,mask) := lap.append (.select t (.literal yesMask) (.literal noMask))
      return lap.append (.binary .xor base mask)
    term := .select ((lap.body.beforeLowerMask? t).getD t) yes no
    if t.isMinimum yes no then
      if lap.body.negates no yes then term := .magnitude yes
      else if lap.body.negates yes no then term := .magnitude no
      else return lap.distance term yes no
  | _ => pure ()
  return lap.append term

def Lap.term (lap : Lap) (slot : Nat) (node : Term) : Lap :=
  let (next,v) := lap.value node
  next.bind slot v

def Lap.test (lap : Lap) (cmp : Cmp) (x y : Arg) (yes : Bool) : Option Lap := do
  let t := lap.body.zeroTest ⟨cmp, ← lap.read x, ← lap.read y, yes⟩
  if let some holds := t.constant? then
    guard holds
    return lap
  return {lap with body := {lap.body with tests := lap.body.tests.push t}}

private def wrappingBin? : IntFn → Option Bin
  | .wrapAdd => some .add | .wrapSub => some .sub | .wrapMul => some .mul
  | .shl => some .shl | .shr => some .shr
  | _ => none

/-- A bit reinterpretation takes the low bits of the target type, then
    restores its canonical sign extension in the lane word. Arithmetic
    below operates on unsigned registers. -/
private def Lap.integer? (lap : Lap) (d : Nat) (op : IntOp) (a b : Arg) : Option Lap := do
  let x ← lap.read a
  if op.fn == .bits then
    let r := op.dst.rep
    if r.bits == 64 || (op.src.bits ≤ r.bits && op.src.signed == r.signed) then
      return lap.bind d x
    if r.signed then
      let (lap,v) := lap.signExtend x (32 - r.bits).toUInt64
      return lap.bind d v
    return lap.term d (.binary .band x (.literal (2^r.bits - 1 : Nat).toUInt64))
  guard (!op.src.signed && !op.dst.rep.signed)
  let y ← lap.read b
  let compare := fun c => lap.term d (.select ⟨c,x,y,true⟩ (.literal 1) (.literal 0))
  match op.fn with
  | .set => return lap.bind d x
  | .cast =>
    guard (op.dst.lo == 0)
    let v ← if op.src.upper ≤ op.dst.hi then pure lap else lap.test .le a (.lit (intWord op.dst.hi)) true
    return v.bind d x
  | .band => return lap.term d (.binary .band x y)
  | .bor => return lap.term d (.binary .bor x y)
  | .xor => return lap.term d (.binary .xor x y)
  | .eq => return compare .eq
  | .lt => return compare .lt
  | .le => return compare .le
  | _ =>
    let bin ← wrappingBin? op.fn
    let (lap,y) := if op.src.bits != 64 && (op.fn == .shl || op.fn == .shr) then
      lap.value (.binary .band y (.literal (op.src.bits - 1).toUInt64))
      else (lap,y)
    let (lap,v) := lap.value (.binary bin x y)
    if op.dst.rep.bits == 64 || op.fn == .shr then return lap.bind d v
    return lap.term d (.binary .band v (.literal (intWord op.dst.rep.upper)))

private def Lap.scalarOp (lap : Lap) (d : Nat) (op : ScalarInstr) : Option Lap := do
  let reg := fun i => lap.read (.reg i)
  match op with
  | .integer op a b => lap.integer? d op a b
  | .copy i | .wordOfOctet i | .wordOfBool i | .bits _ i =>
    return lap.bind d (← reg i)
  | .boolSet b => return lap.bind d (some (.literal (if b then 1 else 0)))
  | .boolXor a b => return lap.term d (.binary .xor (← reg a) (← reg b))
  | .octetOfWord w | .fromBits .binary32 w =>
    let limit := match op with | .octetOfWord _ => 255 | _ => 0xffffffff
    let tested ← lap.test .le w (.lit limit) true
    return tested.bind d (← lap.read w)
  | .fromBits .binary64 w => return lap.bind d (← lap.read w)
  | .project .. | .tag .. => none
  | _ =>
    let typed ← op.traverse reg lap.read
    return lap.term d (.scalar typed)

def Lap.scalar (lap : Lap) (ty : Nat → Ty) : Op → Option Lap
  | .set d x => do return lap.bind d (← lap.read x)
  | .countZeros side d x => do return lap.term d (.zeros side (← lap.read x))
  | .bin op d x y => do
    return lap.term d (.binary op (← lap.read x) (← lap.read y))
  | .select cmp d x y a b => do
    return lap.term d (.select ⟨cmp,← lap.read x,← lap.read y,true⟩ (← lap.read a) (← lap.read b))
  | .scalar d op => lap.scalarOp d op
  | .move i d => do
    guard ((ty i).isScalar)
    let v ← lap.read (.reg i)
    return (lap.bind i none).bind d v
  | .clear i | .drop i => do
    guard ((ty i).isScalar)
    return lap.bind i none
  | _ => none

end Vive.Core.Loops.Lanes
