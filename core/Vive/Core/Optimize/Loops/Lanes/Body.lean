-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Helpers
import Vive.Core.Optimize.Loops.Lanes.PackedWord
import Vive.Core.Optimize.Loops.Lanes.Transfer
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Optimize.Loops.Lanes.Widths
import Vive.Core.Optimize.Loops.Lanes.Frontier
import Vive.Core.SSA.WordFacts.Definitions

namespace Vive.Core.Loops.Lanes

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

/-- A reverse transfer clips from its first wrapped address. Only the
    other spans guarantee that the mathematical address fits. -/
def Body.fittedSpans (body : Body) : List Span :=
  body.requiredSpans.filter (!·.descending)

/-- Try the bounds shared with ordinary lanes before using a prefix. -/
def Body.fittedMap (body : Body) (bounds : Thunk StoredWord.Bounds) : Bool :=
  !body.stores.isEmpty && !body.readsAfterStore &&
    (body.tests.all (·.fittedMap body bounds.get) ||
      let spans := body.fittedSpans
      let fitted := body.upperBounds spans
      body.tests.all fun t => t.fittedMap body fitted || t.fittedCells body spans)

/-- An operand that a complete lap can bind at its entry. -/
inductive ConditionInput where
  | word (value : Arg)
  | extent (view : Nat)
  deriving DecidableEq

/-- An unresolved comparison whose operands come directly from the loop
    entry. Both complete laps must return those operand homes intact. -/
structure Condition where
  cmp : Cmp
  left : ConditionInput
  right : ConditionInput
  deriving DecidableEq

/-- A stable branch selects a byte descriptor for a single lane read. -/
structure ReadChoice where
  test : Condition
  view : Nat
  alternative : Nat
  primaryOnTrue : Bool

/-- The selected descriptors in evaluation order and indexed by their
    substituted view. A presence test relies on a fitted read. -/
structure StreamReads where
  fitsPresence : Bool := false
  choices : Array ReadChoice := #[]
  byView : Std.HashMap Nat ReadChoice := {}

inductive PrefixInput where
  | direct
  | negated
  | biased (bias : Value)
  | predicate (rule : Value)
  | constant (value : UInt64)

inductive PrefixOutput where
  | extrema (key result : Value)
  | bitwise (mask : Value)
  | modular (input : PrefixInput) (result : Value) (startsWithInput : Bool)

/-- An inclusive prefix feeds the only store. Its independent input
    precedes the update; its consumer has only the updated key and
    invariant words. The native group guards the word inputs at entry. -/
structure StoredPrefix where
  site : Nat
  slot : Nat
  op : Combine
  src : Span
  dst : Span
  output : PrefixOutput

/-- A stored carry can use a packed network or execute consecutive
    fitted cells in source order. -/
inductive PrefixPlan where
  | packed (scan : StoredPrefix)
  | ordered

def PrefixPlan.sharedPublication : PrefixPlan → Bool
  | .packed scan => (scan.output matches .modular (.predicate _) .. | .modular (.constant _) ..)
  | .ordered => true

def prefixBinary (op : Bin) (x y : Nat) : Bool :=
  match op with
  | .add | .sub | .mul | .band | .bor | .xor => true
  | .shl => decide (y < 32)
  | .shr => decide (x < UInt32.size ∧ y < 32)
  | _ => false

/-- A packed bitwise scan consumes one cell, combines it with its previous
    state and stores the new cell, optionally XORed with an invariant word.
    Only the final store test may depend on the carried state. -/
private def Body.bitwiseMask? (body : Body) (cursors : Array Nat)
    (r : Reduction) (site : Nat) (stored : Value) (layout : ByteLayout) : Option Value := do
  let .term i := r.value | none
  guard (body.terms[i]! matches .read _)
  let mask ← if stored == .term site then pure (.literal 0) else do
      let .term j := stored | none
      let .binary .xor a b := body.terms[j]! | none
      if a == .term site then pure b else if b == .term site then pure a else none
  let invariant (terms : Array Bool) : Value → Bool
    | .literal _ => true
    | .input k => !cursors.contains k && k != r.slot
    | .term j => terms[j]!
  let mut terms := #[]
  for t in body.terms do
    match t with
    | .read _ => terms := terms.push false
    | .binary op a b =>
      -- The scalar mask keeps all 64 bits, so the vector shift bounds
      -- do not apply. Use the same binary operators.
      terms := terms.push (prefixBinary op 0 0 && invariant terms a && invariant terms b)
    | _ => return ← none
  guard (invariant terms mask && body.tests.all fun t => t.left == stored && t.acceptsUpper layout.maxValue.toNat)
  return mask

private def Body.storedPrefix? (body : Body) (cursors : Array Nat)
    (r : Reduction) (site : Nat) : Option StoredPrefix := do
  let [src] := body.reads.toList | none
  let [(dst,stored)] := body.fields.toList | none
  guard (!body.readsAfterStore && body.windows.isEmpty && !body.ambient && dst.contiguous)
  if r.op.isBitwise then
    guard (src.layout == dst.layout && src.contiguous && (src.layout matches .u8 | .u16le | .u32le))
    let mask ← body.bitwiseMask? cursors r site stored dst.layout
    return ⟨site,r.slot,r.op,src,dst,.bitwise mask⟩
  guard (r.op == .greatest || r.op == .least)
  guard (src.layout == .u32le && (src.contiguous || src.descending) && dst.layout == .u32le)
  -- Wrapping arithmetic agrees in the low 32 bits. Comparisons,
  -- right shifts and the carried/stored values need the full word.
  let maxInput := fun (_ : Nat) => UInt32.size - 1
  let bounds := body.upperWith maxInput
  let upper := fun (v : Value) => v.boundWith bounds maxInput
  let small := fun v => decide (upper v < UInt32.size)
  let valid (terms : Array Bool) (before : Bool) : Value → Bool
    | Value.literal x => decide (x.toNat < UInt32.size)
    | .term j => terms[j]! && (before || decide (site ≤ j))
    | .input slot => !cursors.contains slot && slot != r.slot
  let mut terms := #[]
  for (t,i) in body.terms.toList.zipIdx do
    if t.changesFPStatus then return ← none
    if i == site then
      guard (valid terms true r.value && small r.value)
      terms := terms.push true
    else
      let before := decide (i < site)
      let supported := match t with
        | .read _ => before
        | .binary op x y => prefixBinary op (upper x) (upper y)
        | .select test .. => small test.left && small test.right
        | _ => false
      terms := terms.push (supported && t.operands.all (valid terms before))
  guard (valid terms false stored && small stored)
  guard (body.tests.all fun t => valid terms true t.left && t.acceptsUpper (upper t.left))
  return ⟨site,r.slot,r.op,src,dst,.extrema r.value stored⟩

private def markTerm (demand : α) (used : Array α) : Value → Array α
  | .term i => used.set! i demand
  | _ => used

/-- Close roots over their operands and floating effects. A substituted
    term, such as a packed carry, supplies a value without its operands. -/
def Body.liveTerms (body : Body) (roots : List Value) (observeFP := true) (substitute : Option Nat := none) : Array Bool := Id.run do
  let mut used := roots.foldl (markTerm true) (Array.replicate body.terms.size false)
  -- In a full lap, arithmetic can set flags even when its result is dead.
  -- During preflight, only the operands of the tests are live.
  for n in [:used.size] do
    let i := used.size - 1 - n
    if observeFP && body.terms[i]!.changesFPStatus then used := used.set! i true
    if used[i]! && substitute != some i then
      used := body.terms[i]!.operands.foldl (markTerm true) used
  return used

private def Test.ordinalZero (t : Test) (i : Nat) : Bool :=
  t.cmp == .eq && ((t.left == .input i && t.right == .literal 0) ||
    (t.right == .input i && t.left == .literal 0))

/-- A common XOR bias orders the carried word and the input. The
    comparison can select their source words or decode its selected key. -/
private def Body.orderedCarry? (body : Body) (carry : Value) (slot : Nat)
    (strip : Value → Value) : Option (Combine × Value) := do
  let operand := fun v =>
    let v := strip v
    if v == .input slot || (body.node? v matches some (.read _)) then some v else none
  let keyed := fun v => do
    if let some raw := operand v then return (raw,Value.literal 0)
    let .binary .xor a b ← body.node? v | none
    if let some raw := operand a then return (raw,b)
    return (← operand b,a)
  let (chosen,decode) := match body.node? (strip carry) with
    | some (.binary .xor l r) =>
      if body.node? l matches some (.select ..) then (l,some r) else (r,some l)
    | _ => (strip carry,none)
  let .select test yes no ← body.node? chosen | none
  let (l,bias) ← keyed test.left
  let (r,mask) ← keyed test.right
  guard (((l == .input slot) != (r == .input slot)) && mask == bias)
  let kind ← if let some decoded := decode then do
    guard (bias == decoded)
    test.extremum? yes no
  else ({test with left := l, right := r} : Test).extremum? (strip yes) (strip no)
  return (kind,bias)

private def Body.stableBias (body : Body) (bias : Value) (cursors : Array Nat) (slot : Nat) : Bool := Id.run do
  let stable := fun | Value.input j => j != slot && !cursors.contains j | _ => true
  if !stable bias then return false
  let used := body.liveTerms [bias] false
  for i in [:used.size] do
    if !used[i]! then continue
    let .binary op x y := body.terms[i]! | return false
    if !prefixBinary op 0 0 || !stable x || !stable y then return false
  return true

/-- A two-state update may inspect the current cell and its incoming
    state. Its comparison operands fit the source width, and the
    recurrence produces a canonical boolean. -/
def Body.isPredicate (body : Body) (rule : Value) (slot : Nat)
    (layout : ByteLayout) (cursors : Array Nat) : Bool := Id.run do
  let bits := layout.bytes * 8
  let top := layout.maxValue.toNat
  let limit := fun i => if i == slot then top else UInt64.size - 1
  let bounds := body.upperWith limit
  let upper := fun (v : Value) => v.boundWith bounds limit
  if upper rule > 1 then return false
  let used := body.liveTerms [rule] false
  for i in [:used.size] do
    unless used[i]! do continue
    let t := body.terms[i]!
    let ok := match t with
      | .read _ => true
      | .binary .shl _ b => decide (upper b < bits)
      | .binary .shr a b => decide (upper a ≤ top ∧ upper b < bits)
      | .binary op _ _ => (Combine.forScan? op).isSome
      | .select test .. => decide (upper test.left ≤ top ∧ upper test.right ≤ top)
      | _ => false
    if !ok then return false
    for v in t.operands do
      if let .input k := v then
        if cursors.contains k then return false
  return true

/-- A variable shift depends on the previous cell and this cell's count.
    Once the helper's selector is fixed, keep the typed rule in order. -/
private def Body.usesVariableShift (body : Body) (carry : Value) : Bool := Id.run do
  let used := body.liveTerms [carry] false
  for i in [:used.size] do
    if used[i]! then
      match body.terms[i]! with
      | .binary .shl _ b | .binary .shr _ b | .binary (.ashr _) _ b =>
        if b.literal?.isNone then return true
      | _ => pure ()
  return false

private def Body.modularPrefix? (body : Body) (cursors : Array Nat)
    (slot site ordinal : Nat) (helperSelected : Bool) : Option PrefixPlan := do
  let [src] := body.reads.toList | none
  let [(dst,stored)] := body.fields.toList | none
  guard (!body.readsAfterStore && body.windows.isEmpty && !body.ambient && !body.terms.any Term.changesFPStatus)
  guard (dst.contiguous && src.contiguous && src.layout == dst.layout &&
    (src.layout matches .u8 | .u16le | .u32le | .u64le))
  -- A source that starts at ordinal zero can use the first input as
  -- its initial key. Later laps use the ordinary recurrence.
  let (carry,initial) := match body.terms[site]! with
    | .select test yes no =>
      if test.ordinalZero ordinal then
        if test.takeTrue then (no,some yes) else (yes,some no)
      else (Value.term site,none)
    | _ => (.term site,none)
  let mask := Value.literal src.layout.maxValue
  let strip := fun v => match body.node? v with
    | some (.binary .band l r) => if l == mask then r else if r == mask then l else v
    | _ => v
  guard (initial.all fun v => body.node? (strip v) matches some (.read _))
  let narrow : Option (Combine × PrefixInput) := do
    if let some (join,bias) := body.orderedCarry? carry slot strip then
      guard (body.stableBias bias cursors slot)
      return (join,.biased bias)
    -- The carry itself must narrow, including its final writeback.
    let merged := strip carry
    guard (merged != carry || src.layout == .u64le)
    let .binary op x y ← body.node? merged | none
    let join ← Combine.forScan? op
    let x := strip x
    let y := strip y
    let arg ← if x == .input slot then some y else if y == .input slot && !(op matches .sub) then some x else none
    if let .literal v := arg then return (join,.constant (if op matches .sub then -v else v))
    guard (body.node? arg matches some (.read _))
    pure (join,if op matches .sub then .negated else .direct)
  let packed := narrow <|> (do
    guard (body.isPredicate carry slot src.layout cursors)
    return (.xor,.predicate carry))
  guard (packed.isSome || (helperSelected && body.usesVariableShift carry))
  guard (body.fittedMap (Thunk.mk fun _ => body.upperBounds))
  let used := body.liveTerms [stored] false (some site)
  guard used[site]!
  for i in [:used.size] do
    if i == site || !used[i]! then continue
    let t := body.terms[i]!
    match t with
    | .binary code .. => guard (Combine.forScan? code).isSome
    | .select cond .. =>
      guard (cond.left matches .input _ | .literal _)
      guard (cond.right matches .input _ | .literal _)
    | _ => return ← none
    for value in t.operands do
      if let .input j := value then guard (j != slot && !cursors.contains j)
  if let some (op,input) := packed then
    return .packed ⟨site,slot,op,src,dst,.modular input stored initial.isSome⟩
  return .ordered

/-- The same extent is used for costing, separation and native emission. -/
inductive MapExtent where
  | separate
  | clipped
  | batch (width : Nat) (fromZero : Bool)
  | rows (count : Nat) (check : Option (Span × Span))
  deriving BEq

/-- A lane plan enters at the source test and resumes it at the first
    unprocessed iteration. Grouped stores validate their predicates before
    committing. An ordered transfer leaves its last fitted lap to the source. -/
structure Plan (p : CheckedProc) where
  private mk ::
  header : Nat
  counter : Nat
  limit : Arg
  body : Body
  wordBounds : Thunk StoredWord.Bounds
  bounds_eq : wordBounds.get = body.upperBounds
  ranges : Thunk WordRanges
  ranges_eq : ranges.get = body.wordRanges
  cursors : Array Nat
  reductions : Array Reduction
  writebacks : Array (Nat × Value)
  fullWords : Thunk (Array Bool)
  full_eq : fullWords.get = body.fullWords ranges.get reductions writebacks
  /-- The largest required prefix in each indexed table’s own element units. -/
  tables : List (Nat × Nat)
  origins : Std.HashMap Nat Backing
  expandedInstructions : Nat
  streams : StreamReads
  testAt : ∃ cmp left right yes no,
    p.code[header]? = some (.step (.cmp cmp left right) yes no)
  commitLanes : Option Nat := none
  mapExtent : MapExtent := .separate
  transfer : Option Transfer
  transfer_eq : transfer = body.transfer? counter reductions wordBounds
  fittedMap : Bool
  fitted_eq : fittedMap = body.fittedMap wordBounds
  storedPrefix : Option PrefixPlan := none

/-- Storage in a packed lane can omit bits that no consumer observes.
    Forward range queries continue to describe the original Core value. -/
def Plan.laneRep (plan : Plan p) (v : Value) : WordRep :=
  match v.wordRep plan.ranges.get, v with
  | .word, .term i => if plan.fullWords.get[i]! then .word else .unsigned32
  | rep, _ => rep

/-- Predicates still requiring group validation within the clipped prefix. -/
def Plan.pendingTests (plan : Plan p) : Array Test :=
  if plan.fittedMap then #[] else
    let body := plan.body
    let fitted := Thunk.mk fun _ => body.upperBounds body.fittedSpans
    body.tests.filter fun t => !(t.fittedMap body plan.wordBounds.get || t.fittedMap body fitted.get)

/-- Once each row span fits, a remaining checked sum of its scaled
    coordinates cannot overflow. -/
def Plan.fittedRow (plan : Plan p) : Bool :=
  !plan.body.readsAfterStore &&
    plan.pendingTests.all fun test => (test.addends? plan.body).any fun (x,y) =>
      plan.body.addressSum x y plan.body.fittedSpans

/-- A changed home cannot carry its header bound to later ordinals. -/
def Plan.stableInput (plan : Plan p) (i : Nat) : Bool :=
  !plan.cursors.contains i && !plan.writebacks.any (·.1 == i) && !plan.reductions.any (·.slot == i)

def Plan.inputUpper (plan : Plan p) (slots : Array Slot) (facts : StoredWord.Frame) (i : Nat) :=
  if slots[i]?.any (·.ty == .word) && plan.stableInput i then StoredWord.Frame.upper facts (.reg i)
  else StoredWord.wordMax

abbrev HeaderBounds := Thunk (Option (Array (Option StoredWord.Frame)))

def Plan.storedBounds (plan : Plan p) (stored : StoredWord.Plan p) :=
  stored.bind fun c => c.table[plan.header]?.join

/-- An invariant source word keeps its header bound throughout a group.
    Propagate it through the expressions used to size native temporaries. -/
def Plan.operandBounds (plan : Plan p) (slots : Array Slot) (stored : StoredWord.Plan p) :=
  match plan.storedBounds stored with
  | some facts => plan.body.upperWith (plan.inputUpper slots facts)
  | none => plan.wordBounds.get

def Plan.headerBounds (plan : Plan p) (stored : StoredWord.Plan p) (retained : HeaderBounds) :=
  if plan.expandedInstructions == 0 then plan.storedBounds stored
  else retained.get.bind fun table => table[plan.header]?.join

/-- The clipped prefix excludes the trip limit. Its advancing counter
    and the stable inputs can contribute bounds to the same expression. -/
def Plan.lapUpper (plan : Plan p) (slots : Array Slot) (facts : StoredWord.Frame) (i : Nat) :=
  if i == plan.counter then facts.upper plan.limit - 1 else plan.inputUpper slots facts i

private def Plan.withCommits (plan : Plan p) (tests := plan.body.tests)
    (stores := plan.body.stores) (writes := plan.writebacks) : Plan p :=
  let body := { plan.body with tests, stores }
  { plan with
    fullWords := Thunk.mk fun _ => body.fullWords plan.ranges.get plan.reductions writes
    full_eq := rfl
    body, writebacks := writes
    transfer := body.transfer? plan.counter plan.reductions plan.wordBounds
    transfer_eq := rfl
    fittedMap := body.fittedMap plan.wordBounds
    fitted_eq := rfl }

/-- Try header bounds only when a constant upper limit could discharge every
    remaining test. Keep the existing widths and original plan on failure. -/
def Plan.fitInputs (plan : Plan p) (stored : StoredWord.Plan p) (retained : HeaderBounds) : Plan p := Id.run do
  if plan.fittedMap || plan.body.tests.isEmpty || plan.body.readsAfterStore then return plan
  let pending := plan.pendingTests
  if !pending.all (·.acceptsUpper 0) then return plan
  let some cap := plan.headerBounds stored retained | return plan
  let upper := plan.lapUpper p.decl.slots.toArray cap
  let bounds := plan.body.upperWith upper
  if !pending.all (fun t => t.acceptsUpper (t.left.boundWith bounds upper)) then return plan
  return plan.withCommits (tests := #[])

/-- A transaction covers at most sixteen source bytes per stream by default.
    A profile can vary the commit boundary to trade guard work against replay. -/
def cellBatch (bytes : Nat) : Nat := max 1 (16 / bytes)

def Plan.naturalBatch (plan : Plan p) : Nat :=
  let written := plan.body.fields.foldl (fun n f => max n f.1.layout.bytes) 1
  let elem := plan.body.reads.foldl (fun n span => max n span.layout.bytes) written
  cellBatch elem

def Plan.groupWidth (plan : Plan p) : Nat :=
  plan.commitLanes.getD plan.naturalBatch

def Plan.withBatch (plan : Plan p) (requested : Nat) : Plan p :=
  {plan with commitLanes := some (max 1 (min requested (2*plan.naturalBatch)))}

/-- A read-only lap with total scalar terms and modular reductions can run
    over the entire fitted prefix. The checked header resumes at the first
    unfitted iteration. Fallible lane predicates need a group commit point. -/
def Plan.fittedReduction (plan : Plan p) : Bool :=
  plan.body.stores.isEmpty && plan.body.tests.isEmpty && !plan.reductions.isEmpty

def Reduction.upper (r : Reduction) (plan : Plan p) : Nat :=
  StoredWord.argBound plan.wordBounds.get (Value.boundArg plan.wordBounds.get r.value)

def Reduction.partialBits (r : Reduction) (plan : Plan p) (fitted : Bool) :=
  let cap := r.upper plan
  match r.op with
  | .mul => 64
  | .xor | .bor | .band | .least | .greatest => storageBits cap
  | .add =>
    let bits := storageBits (cap * plan.groupWidth)
    if fitted then max 32 bits else bits

/-- An extremum or bitwise partial fits the operand width at every positive length. A narrow sum
needs enough headroom for all contributions before flushing to the word. -/
def Reduction.lapLimit? (r : Reduction) (plan : Plan p) (bits : Nat) : Option Nat :=
  let cap := r.upper plan
  if r.op == .add && bits < 64 && cap != 0 then some ((2^bits-1)/cap) else none

private def combine? : Term → Option (Combine × Value × Value)
  | .binary bin a b => (Combine.ofBin? bin).map (fun op => (op,a,b))
  | .select t a b => (t.extremum? a b).map (fun op => (op,a,b))
  | _ => none

private def reduction? (body : Body) (slot : Nat) : Value → Option Reduction
  | .term k => do
    let (operation,left,right) ← combine? (← body.terms[k]?)
    if left == .input slot then return ⟨slot,operation,right⟩
    if right == .input slot then return ⟨slot,operation,left⟩
    none
  | _ => none

private def increment (body : Body) (slot : Nat) : Value → Bool
  | .term k => match body.terms[k]? with
    | some (.binary .add (.input i) (.literal 1)) | some (.binary .add (.literal 1) (.input i)) => i == slot
    | _ => false
  | _ => false

private def independent (body : Body) (fixed : Nat → Bool) : Array Bool := Id.run do
  let mut out := #[]
  for node in body.terms do
    let ok := fun | Value.input i => fixed i | .literal _ => true | .term k => out[k]!
    out := out.push (node.operands.all ok)
  return out

private def prefixCursor? (unitCursors : Array Nat) (relation : IR.WordRelation) (index limit : Arg) :
    Option (Nat × Arg) := do
  let .reg i := index | none
  guard (unitCursors.contains i)
  match relation with
  | .less | .atMost | .different => return (i,limit)
  | _ => none

def Value.arg? : Value → Option Arg
  | .input i => some (.reg i)
  | .literal n => some (.lit n)
  | _ => none

private def ConditionInput.ofValue? (body : Body) (v : Value) : Option ConditionInput := do
  if let some arg := v.arg? then return .word arg
  let .term i := v | none
  let .extent view ← body.terms[i]? | none
  return .extent view

private def Condition.ofTest? (body : Body) (t : Test) : Option Condition := do
  return ⟨t.cmp, ← ConditionInput.ofValue? body t.left, ← ConditionInput.ofValue? body t.right⟩

private def Condition.agrees (a b : Condition) : Bool :=
  a == b || (a.cmp == .eq && b.cmp == .eq && a.left == b.right && a.right == b.left)

/-- A binary split can use any stable comparison. Additional cases must
    be disjoint equalities on the same entry operand. -/
private def Condition.key? : Condition → Option (ConditionInput × UInt64)
  | ⟨.eq, input, .word (.lit n)⟩ | ⟨.eq, .word (.lit n), input⟩ => some (input,n)
  | _ => none

private def Condition.distinctKey (a b : Condition) : Bool :=
  match a.key?, b.key? with
  | some (x,i), some (y,j) => x == y && i != j
  | _, _ => false

private def Condition.hasExtent (t : Condition) : Bool :=
  (t.left matches .extent _) || (t.right matches .extent _)

/-- State along the default lap at the first test of each possible key.
    Earlier tests on distinct literals have already taken their false edge. -/
structure LapEntry where
  lap : Lap
  pc : Nat
  visited : Nat := 0
  present : Array Nat := #[]
  endpoint : Bool := false
  branched : Bool := false

inductive Arm where
  | fallback
  | matching (test : Condition) (entry : LapEntry)

structure SplitTrace where
  cases : Array (Condition × LapEntry) := #[]
  work : Nat := 0

def SplitTrace.isEmpty (trace : SplitTrace) : Bool := trace.cases.isEmpty

/-- Share the allowance for visiting source operations, expanding calls,
    and inspecting frame slots across the matching and default laps. -/
private def Arm.follow? (arm : Arm) (trace : SplitTrace) (test : Condition)
    (entry : LapEntry) (budget : Nat) : Option (Bool × SplitTrace) := do
  match arm with
  | .matching key _ =>
    if key.agrees test then return (true,trace)
    guard (key.distinctKey test)
    return (false,trace)
  | .fallback =>
    let probes := trace.work + trace.cases.size
    guard (trace.cases.size ≤ 1 || probes ≤ budget)
    if trace.cases.any (fun (key,_) => key.agrees test) then
      return (false,{trace with work := probes})
    if let some (first,_) := trace.cases[0]? then guard (first.distinctKey test)
    -- Each additional plan inspects the scalar frame and the terms in
    -- its retained prefix. Charge before publishing the snapshot.
    let body := entry.lap.body
    let work := probes + entry.lap.frame.size + body.terms.size + body.tests.size +
      body.windows.size + body.stores.size + entry.present.size
    guard (trace.isEmpty || work ≤ budget)
    return (false,⟨trace.cases.push (test,entry),work⟩)

/-- Identify the extent tested against a known word on an equality edge. -/
private def Test.equalExtent? (t : Test) (body : Body) (word : Value) : Option Nat := do
  guard (t.cmp == .eq)
  let value ← if t.left == word then some t.right
    else if t.right == word then some t.left else none
  let .term i := value | none
  let .extent view ← body.terms[i]? | none
  return view

/-- A checked read cannot start at the end of its own view. Consume the
    load on the unequal edge only when it uses the exact tested address
    and contributes a span to the fitted prefix (Span.fit_before). -/
private def Lap.endRead? (lap : Lap) (t : Test) (ty : Nat → Ty) (op : Instr) :
    Option (Lap × Nat × Nat) := do
  let .step (.byteLoad dst view index layout) next _ := op | none
  let address ← lap.read index
  guard (address != .literal 0 && t.equalExtent? lap.body address == some view)
  let .whole root ← lap.views[view]?.join | none
  guard (view == root)
  let lap ← lap.primitive ty (.byteLoad dst view index layout)
  let .term i ← lap.read (.reg dst) | none
  let .read _ ← lap.body.terms[i]? | none
  return (lap,next,view)

/-- Both loads write the same slot and reach the same next operation.
    Represent their shared index and layout by a read from the immutable
    slot, bound to the selected descriptor for the fitted prefix. -/
private def Lap.chooseRead? (lap : Lap) (p : CheckedProc) (ty : Nat → Ty)
    (test : Condition) (yes no : Nat) : Option (Lap × ReadChoice × Nat) := do
  let .step (.byteLoad slot first index layout) a _ ← p.code[yes]? | none
  let .step (.byteLoad other second offset kind) b _ ← p.code[no]? | none
  guard (slot == other && kind == layout && offset == index && first != second)
  let finish ← LiteralBranches.join? p a b
  let primary := ty first == .bytes
  let (view,alt) := if primary then (first,second) else (second,first)
  guard (ty view == .bytes && (ty alt == .bytes || ty alt == .mutbytes))
  let .whole v ← lap.views[view]?.join | none
  let .whole a ← lap.views[alt]?.join | none
  guard (v == view && a == alt)
  let lap ← lap.primitive ty (.byteLoad slot view index layout)
  return (lap,⟨test,view,alt,primary⟩,finish.val)

/-- Count reads once. Only a sole read of a view can substitute its
    descriptor without changing the address of an independent read. -/
private def Lap.streamReads? (lap : Lap) (p : CheckedProc) (head : Nat)
    (present : Array Nat) (choices : Array ReadChoice) (endpoint : Bool) : Option StreamReads := do
  if present.isEmpty && choices.isEmpty then return {}
  -- A shifted read from the destination would send overlapping streams
  -- back to scalar execution. Keep their original ordered schedule.
  if endpoint then
    let dst := lap.body.singleStore?
    guard (dst.isSome || lap.body.stores.isEmpty)
    guard (dst.all fun (out,_) => lap.body.reads.all fun src => src.view != out.view || src == out)
  let mut reads : Std.HashMap Nat Nat := {}
  for src in lap.body.reads do reads := reads.insert src.view (reads.getD src.view 0 + 1)
  for view in present do
    let some (.whole root) := lap.views[view]?.join | none
    guard (view == root && p.occupiedAt head view && reads.contains view)
  let mut byView : Std.HashMap Nat ReadChoice := {}
  for c in choices do
    guard (p.occupiedAt head c.view && p.occupiedAt head c.alternative &&
      reads[c.view]? == some 1 && !byView.contains c.view)
    byView := byView.insert c.view c
  return { fitsPresence := !present.isEmpty && !endpoint, choices, byView }

def Lap.enter (p : CheckedProc) (head : Nat) (slots : Array Slot) (unitCursors : Array Nat) (known : List (Nat × UInt64))
    (size : Nat) : Lap := Id.run do
  -- Resume each batch with the scalar homes live at the header.
  -- A formal or addressable place can also be observable by the caller.
  let arity := p.decl.args.length
  let mut initial : Array (Option Value) := slots.mapIdx fun i s =>
    if s.ty.isScalar && (i < arity || s.placeHome.isSome || p.occupiedAt head i)
    then some (Value.input i) else none
  -- A prepared SSA result can dominate this header after removing
  -- an untaken edge from the source graph.
  for (i,v) in p.graph.values[head]! do
    let .result _ home true := v | continue
    if i == home && slots[i]!.ty.isScalar && initial[i]!.isNone then
      initial := initial.set! i (some (Value.input i))
  for (i,n) in known do
    if initial[i]? matches some (some (Value.input _)) then initial := initial.set! i (some (.literal n))
  let views := slots.mapIdx fun i s => if s.ty.isByteView then some (ViewBinding.whole i) else none
  -- Bound the expanded callees across the whole lap, including repeated
  -- visits to the same acyclic helper from distinct call sites.
  return {frame := initial, views, cursors := unitCursors, mapperSteps := Lap.allowance size}

/-- A source cell read borrows, copies its scalar, and ends the loan. The
    group's table test admits every possible key before it starts. -/
private def Lap.cellImage? (lap : Lap) (p : CheckedProc) (slots : Array Slot) (inside : Nat → Bool)
    (head next loan view : Nat) (key : Arg) : Option (Lap × Nat) := do
  guard (p.occupiedAt head view)
  let (elem,limit) ← match slots[view]!.ty with
    | .array n elem | .ref (.array n elem) => some (elem,some n)
    | .slice elem | .buf elem | .ref (.buf elem) => some (elem,none)
    | _ => none
  let rep := (← elem.intDomain?).rep
  guard (!rep.signed && inside next)
  let .step (.scalar dst (.project home ⟨true,[]⟩)) dropPC _ ← p.code[next]? | none
  guard (home == loan && inside dropPC)
  let .step (.drop released) finish _ ← p.code[dropPC]? | none
  guard (released == loan)
  let lap := lap.withLimits
  let value ← lap.read key
  let count := value.capIn lap.limits [] + 1
  guard (limit.all (count ≤ ·) && count * (rep.bits / 8) < UInt64.size)
  return (lap.load dst (.imageRead (.cells view) count rep value), finish)

/-- Follow one lap and retain each checked exit in source order. -/
def Lap.run? (start : Lap) (effects : EffectPlan) (p : CheckedProc)
    (slots : Array Slot) (inside : Nat → Bool) (count head first : Nat)
    (arm : Option Arm) (onCell : Option (Lap → Op → Option Lap) := none)
    (ordinal : Option Nat := none) (post : Helpers.Joins := Thunk.mk fun _ => Helpers.lapJoins? p inside head first)
    (joinStore := false) :
    Option (Lap × SplitTrace × StreamReads) := do
  let ty := fun (i : Nat) => slots[i]!.ty
  let budget := Lap.allowance (count + slots.size)
  let (entry,trace) : LapEntry × SplitTrace := match arm with
    | some (.matching test atTest) => (atTest,{cases := #[(test,atTest)]})
    | _ => ({lap := start,pc := first},{})
  let mut endpoint := entry.endpoint
  let mut present := entry.present
  let mut choices := #[]
  let mut decision := trace
  let mut lap := entry.lap
  let mut branched := entry.branched
  let mut pc := entry.pc
  let origin := entry.visited
  let helpers := entry.lap.mapperSteps
  let mut visited := origin
  for _ in [origin:count] do
    if pc == head then break
    visited := visited + 1
    guard (inside pc)
    match ← p.code[pc]? with
    | .jump dst => pc := dst
    | .step (.cmp c x y) next other =>
      let t := Test.mk c (← lap.read x) (← lap.read y) true
      if let some taken := t.constant? then pc := if taken then next else other
      else if next == other then pc := next
      else if inside next && !inside other then
        lap ← lap.test c x y true
        pc := next
      else if inside other && !inside next then
        lap ← lap.test c x y false
        pc := other
      else if ordinal.any t.ordinalZero then
        let (result,finish) ← Helpers.branchAt? effects p slots post pc lap
        guard (inside finish)
        lap := result
        pc := finish
      else if let some (result,finish,view) := lap.endRead? t ty p.code[other]! then
        guard (inside next && inside other)
        lap := result
        pc := finish
        present := present.push view
        endpoint := true
      -- Select the arm before its first ambient operation. A later
      -- pure branch can join the arithmetic through a selection.
      else if let some test := (Condition.ofTest? lap.body t).filter
          (fun test => if arm.isNone then !test.hasExtent else !lap.body.ambient) then
        if let some path := arm then
          let (take,tests) ← path.follow? decision test
            ⟨lap,next,visited,present,endpoint,branched⟩ budget
          decision := tests
          pc := if take then next else other
        else if let some (result,choice,join) := lap.chooseRead? p ty test next other then
          lap := result
          choices := choices.push choice
          pc := join
        else
          guard joinStore
          let (result,finish) ← Helpers.branchAt? effects p slots post pc lap true
          guard (inside finish)
          lap := result
          pc := finish
      else if let some (result,finish) := Helpers.branchAt? effects p slots post pc lap then
        guard (inside finish)
        lap := result
        pc := finish
      else
        guard (inside next && inside other)
        branched := true
        present := present.push (← t.equalExtent? lap.body (.literal 0))
        pc := other
    | .step (.call name _ actuals windows) next _ =>
      if let some expanded := Helpers.expand effects name lap actuals windows (allowAmbient := true) then
        lap := expanded
      else
        let path ← arm
        let want := path matches .matching ..
        let (nextLap,test) ← Helpers.expandEntry? effects name lap actuals windows want
        let condition ← Condition.ofTest? nextLap.body test
        let (take,tests) ← path.follow? decision condition
          ⟨lap,pc,visited-1,present,endpoint,branched⟩ budget
        guard (take == want)
        decision := tests
        lap := nextLap
      pc := next
    | .step op next _ =>
      if let .borrowCell loan view key := op then
        if onCell.isNone then
          let (result,finish) ← lap.cellImage? p slots inside head next loan view key
          lap := result
          pc := finish
          continue
      lap ← (onCell.bind fun f => f lap op) <|> lap.primitive ty op
      pc := next
    | _ => return ← none
  guard (pc == head && (!lap.body.reads.isEmpty || lap.body.wordStore?.isSome))
  guard (!branched || !lap.body.terms.any Term.changesFPStatus)
  let work := decision.work + (visited-origin) + (helpers-lap.mapperSteps)
  return (lap,{decision with work},← lap.streamReads? p head present choices endpoint)

private def Lap.updates (lap : Lap) (initial : Array (Option Value)) :
    Array Nat × Array Reduction × Array (Nat × Value) := Id.run do
  let mut cursors := #[]
  let mut reductions := #[]
  let mut writes := #[]
  -- A scan or reduction publishes the full scalar frame. A memory map
  -- needs only the live scalar homes when it advances to the next group.
  let fullFrame := lap.body.stores.isEmpty
  for i in [:initial.size] do
    if (!fullFrame && initial[i]!.isNone) || lap.frame[i]! == initial[i]! then continue
    let some v := lap.frame[i]! | continue
    if increment lap.body i v then cursors := cursors.push i
    else if let some r := reduction? lap.body i v then reductions := reductions.push r
    else writes := writes.push (i,v)
  return (cursors,reductions,writes)

private def Body.tableExtents? (body : Body) (bounds : Thunk StoredWord.Bounds)
    (ty : Nat → Ty) (ok : Value → Bool) : Option (List (Nat × Nat)) := do
  let mut tables : Std.HashMap Nat Nat := {}
  for term in body.terms do
    if let .gather view layout index := term then
      guard ((ty view).byteCarrier == .bytes && ok index)
      let bytes := gatherExtent bounds.get layout index
      guard (bytes < UInt64.size)
      tables := tables.insert view (max bytes (tables.getD view 0))
    if let .imageRead (.cells view) count _ index := term then
      guard (ok index)
      tables := tables.insert view (max count (tables.getD view 0))
  return tables.toList

def Plan.hasGather (plan : Plan p) : Bool :=
  !plan.tables.isEmpty || plan.body.terms.any (fun t => t matches .imageRead ..)

def Plan.hasFloat (plan : Plan p) : Bool :=
  plan.body.terms.any fun t => (t matches .scalar _) || t.checkedConversion

/-- One unconditional test of a word's bits. Payload selection and
    floating status ask different questions about the same test. -/
structure MaskedChoice where
  term : Nat
  mask : UInt64
  limit : UInt64
  replacement : UInt64
  other : Value

def Body.maskedChoice? (body : Body) (t : Term) : Option MaskedChoice := do
  let .select ⟨.lt, .literal limit, .term m, true⟩ (.literal replacement) other := t | none
  let .binary .band (.term term) (.literal mask) ← body.terms[m]? | none
  return { term, mask, limit, replacement, other }

/-- Does the choice replace every possible quiet arithmetic NaN? -/
private def Body.overwritesNaN? (body : Body) (precision : IEEE.Precision) (t : Term) : Option Nat := do
  let r ← body.maskedChoice? t
  guard (r.limit < (quietMask precision &&& r.mask) && (body.binaryInput? precision r.term).isSome)
  return r.term

/-- An arithmetic NaN can carry either operand's payload. Follow its
    uses up to the stores and frame writebacks. In a direct binary chain
    each new arithmetic result has its own possible quiet payload. -/
private def Plan.normalizesPayloads (plan : Plan p) : Bool := Id.run do
  if !plan.body.directBinary then return false
  let precision := plan.body.binaryPrecision
  let mut payloads : Array PayloadOrigins := #[]
  let origins (terms : Array PayloadOrigins) : Value → PayloadOrigins
    | .term i => terms[i]!
    | _ => .clean
  for t in plan.body.terms do
    if t matches .scalar (.binary ..) then
      payloads := payloads.push (.one payloads.size)
    else
      let mut inherited := t.operands.foldl (fun current v => current.join (origins payloads v)) PayloadOrigins.clean
      if let some n := plan.body.overwritesNaN? precision t then
        inherited := inherited.overwrite payloads[n]!
      payloads := payloads.push inherited
  let exact := fun v => origins payloads v == .clean
  return plan.body.fields.all (exact ·.2) &&
    plan.writebacks.all (fun (slot,v) => !p.occupiedAt plan.header slot || exact v)

def Plan.packedWord? (plan : Plan p) : Option PackedWord := do
  let found ← match plan.reductions with
    | #[r] => do
      guard plan.fittedReduction
      plan.body.wordFold? r
    | #[] => do
      guard plan.fittedMap
      let (span,word) ← plan.body.wordStore?
      let arg ← word.arg?
      if let .reg i := arg then guard (plan.stableInput i)
      return ⟨span,.emit arg⟩
    | _ => none
  guard (!plan.hasFloat && !plan.hasGather && plan.body.windows.isEmpty)
  return found

/-- A selected descriptor supplies exactly one read. Fitting and
    separation use its selected length and address together. -/
private def Plan.validChoices (plan : Plan p) : Bool :=
  plan.streams.choices.isEmpty || (plan.fittedMap && plan.body.singleStore?.isSome &&
    plan.body.windows.isEmpty && plan.tables.isEmpty && plan.reductions.isEmpty &&
    !plan.body.terms.any (fun t => t matches .extent _) && (!plan.hasFloat || plan.normalizesPayloads))

private abbrev ArmPlanner (p : CheckedProc) := Option Arm → Bool → Option (Plan p × SplitTrace)

/-- Interpret original checked operations along a complete backedge, preserving
slot identity through copies. The lap's final transfer must make every read
and guard a function of the ordinal and stable inputs. Independent reductions
are the only additional loop-carried words that a group can update. -/
private def compileLap (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (cmp : Cmp) (left right : Arg) (yes no : Nat)
    (h : p.code[head]? = some (.step (.cmp cmp left right) yes no)) (helperSelected : Bool) : Option (ArmPlanner p) := do
  let inside := fun pc => members.binSearchContains pc (· < ·)
  let taken := inside yes
  guard (taken != inside no)
  let first := if taken then yes else no
  let relation := cmp.edge taken
  let (counter,limit) ← prefixCursor? unitCursors relation left right <|>
    prefixCursor? unitCursors relation.flip right left
  let slots := p.decl.slots.toArray
  let ty := fun (i : Nat) => slots[i]!.ty
  let start := Lap.enter p head slots unitCursors known members.size
  let initial := start.frame
  let post := Thunk.mk fun _ => Helpers.lapJoins? p inside head first
  return fun arm joinStore => do
    let (lap,decision,streams) ← start.run? effects p slots inside members.size head first arm (ordinal := some counter) (post := post) (joinStore := joinStore)
    for t in (decision.cases.map Prod.fst).toList ++ (streams.choices.map ReadChoice.test).toList do
      let stable : ConditionInput → Bool
        | .word (.lit _) => true
        | .word (.reg i) => p.occupiedAt head i && lap.frame[i]! == initial[i]!
        | .extent i => match lap.views[i]?.join with
          | some (.whole view) => p.occupiedAt head i && view == i
          | _ => false
      guard (stable t.left && stable t.right)
    let (cursors,reductions,writes) := lap.updates initial
    guard (cursors.contains counter)
    let spans := lap.body.requiredSpans
    guard (spans.all fun s => cursors.contains s.cursor &&
      s.base.all fun
        | .word c => lap.frame[c.axis]! == initial[c.axis]! && !cursors.contains c.axis
        | .cell i _ => lap.frame[i]! == initial[i]! && !cursors.contains i
        | .extent view => p.occupiedAt head view && (match lap.views[view]?.join with
          | some (.whole root) => root == view
          | _ => false))
    let fixed := fun (i : Nat) => lap.frame[i]! == initial[i]! || cursors.contains i
    if let .reg i := limit then guard (lap.frame[i]! == initial[i]!)
    let terms := independent lap.body fixed
    for i in [:lap.body.terms.size] do
      if lap.body.terms[i]!.changesFPStatus then guard terms[i]!
    let ok := fun | Value.input i => fixed i | .literal _ => true | .term k => terms[k]!
    let scan : Option PrefixPlan ←
      if writes.all (fun w => ok w.2) && reductions.all (fun r => ok r.value) &&
          lap.body.tests.all (fun t => ok t.left && ok t.right) &&
          lap.body.fields.all (fun (_,v) => ok v) then pure none
      else do
        guard (!streams.fitsPresence && streams.choices.isEmpty)
        match writes.toList,reductions.toList with
        | [],[r] =>
          guard (ok r.value)
          let some (.term site) := lap.frame[r.slot]! | none
          (some ∘ PrefixPlan.packed) <$> lap.body.storedPrefix? cursors r site
        | [(slot,.term site)],[] => some <$> lap.body.modularPrefix? cursors slot site counter helperSelected
        | _,_ => none
    guard (!lap.body.stores.isEmpty || !reductions.isEmpty || !lap.body.tests.isEmpty)
    let body := lap.body
    let bounds := Thunk.mk fun _ => body.upperBounds
    let tables ← body.tableExtents? bounds ty ok
    let ranges := Thunk.mk fun _ => body.wordRanges
    let full := Thunk.mk fun _ => body.fullWords ranges.get reductions writes
    let plan : Plan p := ⟨head,counter,limit,body,bounds,rfl,ranges,rfl,
      cursors,reductions,writes,full,rfl,tables,{},start.mapperSteps-lap.mapperSteps,streams,⟨cmp,left,right,yes,no,h⟩,none,.separate,
      body.transfer? counter reductions bounds,rfl,body.fittedMap bounds,rfl,scan⟩
    if body.reads.isEmpty then guard plan.packedWord?.isSome
    if scan.isSome then guard tables.isEmpty
    return (plan,decision)

private def prepareArms? (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (helperSelected := false) : Option (ArmPlanner p) :=
  match h : p.code[head]? with
  | some (.step (.cmp cmp left right) yes no) => compileLap effects p head members unitCursors known cmp left right yes no h helperSelected
  | _ => none

def compile? (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let plan ← prepareArms? effects p head members unitCursors known
  ((plan none false).map Prod.fst).filter Plan.validChoices

structure Split (p : CheckedProc) where
  private mk ::
  branches : List (Condition × Plan p)
  fallback : Plan p

def Split.arms (s : Split p) : List (Plan p) :=
  s.branches.map Prod.snd ++ [s.fallback]

/-- Both choices keep the original effects. Change the selected value in
    the final store and in any register that carries it out of the loop. -/
def Plan.resultSplit? (plan : Plan p) : Option (Split p) := do
  guard (plan.reductions.isEmpty && plan.storedPrefix.isNone)
  let store ← plan.body.stores.back?
  let #[(span,.term id)] := store.fields | none
  let .select test a b ← plan.body.terms[id]? | none
  let stable := fun
    | Value.input i => p.occupiedAt plan.header i && plan.stableInput i
    | .literal _ => true
    | _ => false
  guard (stable test.left && stable test.right && a != b)
  let key ← Condition.ofTest? plan.body test
  let arm := fun value =>
    let stores := plan.body.stores.pop.push (Stores.single span value)
    let writes := plan.writebacks.map fun (slot,v) => (slot, if v == .term id then value else v)
    plan.withCommits (stores := stores) (writes := writes)
  let (yes,no) := if test.takeTrue then (a,b) else (b,a)
  return ⟨[(key,arm yes)],arm no⟩


def Plan.wordCap (plan : Plan p) (value : Value) : Nat :=
  (value.range plan.ranges.get.facts).upper

/-- Determine a uniform answer from the proved range of each lane operand. -/
def Test.decideWith? (test : Test) (upper : Value → Nat) : Option Bool := do
  let lo (v : Value) := v.literal?.getD 0
  let hi (v : Value) := StoredWord.ceiling (upper v)
  return (← test.cmp.onIntervals (lo test.left) (hi test.left) (lo test.right) (hi test.right)) == test.takeTrue

def Plan.decideTest? (plan : Plan p) (test : Test) : Option Bool :=
  test.decideWith? plan.wordCap

/-- A used input is invariant or a unit cursor. Only an invariant keeps
    its header value at every ordinal. Computed terms use the lane DAG. -/
def Plan.operandCap (plan : Plan p) (stored : StoredWord.Plan p) (v : Value) : Nat :=
  match v with
  | .input i => if plan.cursors.contains i then plan.wordCap v
    else (stored.upper? plan.header (.reg i)).getD StoredWord.wordMax
  | _ => plan.wordCap v

def Plan.signed32 (plan : Plan p) (value : Value) : Bool :=
  (value.range plan.ranges.get.facts).signed32

def Plan.fitsInt32 (plan : Plan p) (signed : Bool) (value : Value) : Bool :=
  if signed then plan.signed32 value else decide (plan.wordCap value < UInt32.size)

def Plan.checkConversion (plan : Plan p) : Term → Bool
  | .fromInt32 _ signed a => !plan.fitsInt32 signed a
  | term => term.checkedConversion

def Plan.spans (plan : Plan p) : List Span :=
  plan.body.requiredSpans.eraseDups

/-- Wide cells can split into separate columns of one result. Byte-only
    packing stays on the ordered path. -/
def Plan.splitsWords (plan : Plan p) : Bool := Id.run do
  if plan.body.stores.size < 2 || plan.hasFloat then return false
  let some first := plan.body.stores[0]? | return false
  let width := plan.body.reads.foldl (fun n src => max n src.layout.bytes) 0
  let same := plan.body.stores.all (·.window.first.view == first.window.first.view)
  return width > 1 && (same || plan.body.stores.all (·.window.first.layout.bytes < width))

private def Plan.integerMap (plan : Plan p) : Bool :=
  plan.body.stores.size == 1 && plan.fittedMap && plan.reductions.isEmpty && plan.storedPrefix.isNone && !plan.hasFloat &&
    plan.body.stores.all (·.window.independentWrites)

/-- Each stream advances from its start with the same ordinal. A
    carried dependency keeps the original ordered loop. -/
private def Plan.pointMap (plan : Plan p) : Bool :=
  plan.integerMap && !plan.hasGather && plan.body.requiredSpans.all fun s =>
    s.contiguous && s.cursor == plan.counter && s.offset == 0 && s.base.isNone

private def Plan.wideStreams (plan : Plan p) :=
  plan.body.stores.any (fun out => !out.window.first.unitByte) ||
    plan.body.reads.any (fun src => !src.unitByte)

/-- Source/destination overlap is checked separately. -/
def Plan.stridedMapCandidate (plan : Plan p) : Bool :=
  plan.integerMap && plan.wideStreams

/-- Earlier stores end before later reads. Later stores may destroy earlier
    inputs, so the complete group's reads must precede its commit. -/
def Span.compacts (dst src : Span) : Bool :=
  dst.view == src.view && dst.base == src.base && dst.cursor == src.cursor &&
    dst.contiguous && src.contiguous && dst.offset ≤ src.offset && dst.scale < src.scale

/-- Stage 64 bytes of contiguous output for an infallible prefix. This
    batch can contain several groups of the cost model's SIMD width.
    Other reads retain their separation requirements over the prefix. -/
def Plan.compactionWidth? (plan : Plan p) : Option Nat := do
  let (dst,_) ← plan.body.singleStore?
  guard (plan.body.reads.any dst.compacts && plan.stridedMapCandidate)
  return 64 / dst.layout.bytes

def Span.rowOrigin? (s : Span) : Option Arg :=
  match s.base with
  | none => some (.lit 0)
  | some (.word c) => if c.scale == 1 && c.divisor == 1 then some (.reg c.axis) else none
  | some (.cell ..) | some (.extent _) => none

/-- Prove that a byte view covers every row and the output is independent. -/
abbrev RowAdmission := (counter view : Nat) → (output : Arg) → (inputs : List Arg) → (bytes : Nat) → Bool

/-- An independent output can use any number of rows that fit on entry.
    With a single other row, the loop can also check the pair dynamically. -/
private def Plan.shortRows? (plan : Plan p) (size width : Nat) (admit : RowAdmission) : Option MapExtent := do
  guard (2 * width < size && size ≤ width * width && plan.writebacks.isEmpty)
  let (dst,_) ← plan.body.singleStore?
  guard (dst.layout.bytes > 1 && !plan.body.reads.isEmpty)
  let spans := plan.spans
  guard (spans.all fun s => s.sameStep dst && s.cursor == plan.counter && s.offset == 0)
  let other := spans.filter (· != dst)
  if let (some output, some inputs) := (dst.rowOrigin?, other.mapM Span.rowOrigin?) then
    if admit plan.counter dst.view output inputs (size * dst.scale) then
      return .rows size none
  let [src] := other | none
  return .rows size (some (dst,src))

/-- At most one complete batch can run when the limit is below twice
    the batch size. Test that batch directly and leave any tail to the
    header. Longer maps can clip the exclusive endpoint in element units. -/
private def Plan.chooseExtent (plan : Plan p) (stored : StoredWord.Plan p) (admit : RowAdmission) : MapExtent := Id.run do
  unless plan.transfer.isNone && !plan.hasGather && plan.streams.choices.isEmpty &&
      plan.integerMap && plan.compactionWidth?.isNone do return .separate
  let upper := match plan.limit with
    | .lit n => n.toNat
    | arg => ((plan.storedBounds stored).map (·.upper arg)).getD StoredWord.wordMax
  let width := min plan.groupWidth upper
  let single := 1 < width && upper < 2 * width
  unless single || plan.wideStreams do return .separate
  if plan.limit matches .lit _ then
    if let some rows := plan.shortRows? upper width admit then return rows
  unless plan.body.requiredSpans.all (fun s =>
      s.cursor == plan.counter && s.contiguous && s.base.isNone && s.offset == 0 &&
      [1,2,4,8].contains s.layout.bytes && p.occupiedAt plan.header s.view) do return .separate
  return if single then .batch width (upper == width) else .clipped

private def selectsLoad (p : CheckedProc) (pc : Nat) : Bool :=
  match p.code[pc]? with
  | some (.step (.cmp ..) yes no) =>
    (p.code[yes]? matches some (.step (.byteLoad ..) ..)) &&
    (p.code[no]? matches some (.step (.byteLoad ..) ..))
  | _ => false

private def Plan.accept (plan : Plan p) : Option Unit := do
  -- A scalar refusal ends the sequence of observable floating-point operations.
  -- A fitted prefix commits every lane whose arithmetic is executed.
  guard (!plan.hasFloat || plan.fittedMap || plan.fittedReduction)
  if plan.body.stores.size > 1 then
    guard ((plan.hasFloat || plan.splitsWords) && plan.fittedMap && plan.reductions.isEmpty &&
      plan.body.stores.all fun out => out.fields.size == 1 && out.window.first.contiguous)
  if plan.body.ambient then
    -- The caller's controls apply to each binary operation, including
    -- ordered replay when an intervening word expression observes NaN bits.
    guard (plan.fittedMap && plan.reductions.isEmpty)
  return ()

private def Plan.sameLayouts (a b : Plan p) : Bool :=
  a.body.reads.isEqv b.body.reads (fun x y => x.layout == y.layout)

private def Plan.reusesRead (plan : Plan p) : Bool := Id.run do
  let mut seen : Std.HashSet (Span.Stream × Nat × Nat × Bool) := {}
  for s in plan.body.reads do
    let (again,next) := seen.containsThenInsert (s.stream,s.offset,s.layout.bytes,s.layout.bigEndian)
    if again then return true
    seen := next
  return false

/-- A uniform schedule usually shares the two arms. An empty input can
    send its presence check to scalar replay. An alternative source that
    is already read can also simplify a whole expression (e.g. max(x,x)). -/
private def Plan.acceptPair (a b : Plan p) (uniform : Option (Plan p)) : Option Unit := do
  let fitted := a.fittedMap && b.fittedMap
  if a.hasFloat || b.hasFloat then
    guard (fitted && a.normalizesPayloads && b.normalizesPayloads)
  let same := a.sameLayouts b
  let different := a.body.reads != b.body.reads
  if let some current := uniform then
    guard (fitted && different && same &&
      (current.streams.fitsPresence || a.reusesRead != b.reusesRead))
  else
    guard (!same || a.body.tests.size != b.body.tests.size ||
      (different && fitted) || (a.storedPrefix.isSome && b.storedPrefix.isSome))

/-- Try joining a publication when the two source stores use the same
    view, index and layout. The interpreted spans must still agree. -/
private def pairedStores (p : CheckedProc) (members : Array Nat) : Bool := Id.run do
  let mut prior := none
  for pc in members do
    if let .step (.byteStore view index _ layout) .. := p.code[pc]! then
      let key := (view,index,layout)
      if let some saved := prior then return saved == key
      prior := some key
  return false

/-- Fit each arm with the entry bounds before testing whether its stores
    and floating-point effects can commit as a group. -/
def compileChoice? (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (stored : StoredWord.Plan p)
    (retained : HeaderBounds) (admit : RowAdmission) (helperSelected := false) : Option (Plan p ⊕ Split p) := do
  let prepare ← prepareArms? effects p head members unitCursors known helperSelected
  let make := fun selected joinStore => do
    let (plan,condition) ← prepare selected joinStore
    let plan := plan.fitInputs stored retained
    guard plan.validChoices
    plan.accept
    return ({plan with mapExtent := plan.chooseExtent stored admit},condition)
  let arm := fun selected => make selected false
  if pairedStores p members then
    if let some (plan,_) := make none true then
      if plan.storedPrefix.any PrefixPlan.sharedPublication then
        return .inl plan
  let uniform : Option (Plan p) := do
    guard (members.any (fun pc => selectsLoad p pc || p.code[pc]! matches .step (.len ..) ..))
    return (← arm none).1
  if let some plan := uniform then
    if !plan.streams.fitsPresence && plan.streams.choices.isEmpty then return .inl plan
  let alternatives : Option (Plan p ⊕ Split p) := do
    let (fallback,tests) ← arm (some .fallback)
    if tests.isEmpty then return .inl (uniform.getD fallback)
    guard (fallback.fittedMap || fallback.storedPrefix.isSome)
    let many := tests.cases.size > 1
    if many then guard (uniform.isNone && fallback.pointMap)
    let budget := Lap.allowance (members.size + p.decl.slots.length)
    let mut work := tests.work
    guard (!many || work ≤ budget)
    let mut branches := #[]
    for (test,entry) in tests.cases do
      let (plan,seen) ← arm (some (.matching test entry))
      work := work + seen.work
      guard (!many || work ≤ budget)
      guard (plan.naturalBatch == fallback.naturalBatch)
      guard ((plan.fittedMap && fallback.fittedMap) || (plan.storedPrefix.isSome && fallback.storedPrefix.isSome))
      if many then guard plan.pointMap else plan.acceptPair fallback uniform
      branches := branches.push (test,plan)
    return .inr ⟨branches.toList,fallback⟩
  alternatives <|> uniform.map Sum.inl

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
      | .scalar (.ofWord .binary32 v) => plan.fitsInt32 false v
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

/-- Advancing all cursors by this period advances each sampled read by a
constant number of records, even when its starting phase differs. Group only
when the common period fits one natural batch, bounding the scalar tail. -/
def Plan.samplePeriod? (plan : Plan p) : Option Nat := do
  guard (plan.body.reads.any (·.divisor > 1) && plan.stridedMapCandidate && plan.compactionWidth?.isNone)
  let batch := plan.naturalBatch
  let mut period := 1
  for src in plan.body.reads do
    if src.divisor > 1 then
      guard (src.divisor ≤ batch)
      period := Nat.lcm period src.divisor
      guard (period ≤ batch)
  return period

/-- Ordered maps need no alias solve. Group validation and independent packed
    maps can avoid a runtime envelope test when custody proves separation. -/
def Plan.needsBacking (plan : Plan p) : Bool :=
  plan.transfer.isNone && !plan.body.stores.isEmpty &&
    (!plan.fittedMap || plan.hasFloat || plan.storedPrefix.isSome || plan.stridedMapCandidate ||
      (plan.mapExtent matches .batch ..) || plan.splitsWords)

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

/-- Request and retain the same origins. A sequential map may still
    need separation for its tables even if its other reads stay ordered. -/
def Plan.backingViews (plan : Plan p) (views : Array Nat) (branch := false) : Array Nat := Id.run do
  if plan.body.stores.isEmpty then return views
  let mut views := views
  if branch || plan.needsBacking then
    for s in plan.body.requiredSpans do views := views.push s.view
  else if !plan.tables.isEmpty then
    for store in plan.body.stores do views := views.push store.window.first.view
  for (table,_) in plan.tables do views := views.push table
  return views

def Plan.withBacking (plan : Plan p) (backing : Backings p) (branch := false) : Plan p := Id.run do
  let views := plan.backingViews #[] branch
  if views.isEmpty then return plan
  let slots := p.decl.slots.toArray
  let mut origins : Std.HashMap Nat Backing := {}
  for view in views do
    if slots[view]!.ty.isByteView then
      if let some b := backing.at? plan.header view then origins := origins.insert view b
  return {plan with origins}

def Split.withBacking (s : Split p) (backing : Backings p) : Split p :=
  let attach := fun (plan : Plan p) => plan.withBacking backing (s.branches.length > 1)
  ⟨s.branches.map (fun (t,p) => (t,attach p)), attach s.fallback⟩

private inductive Demand where
  | dead
  | operand
  | stored (view : Nat)
  deriving Inhabited

/-- Position of the last potentially refusing conversion with respect
    to the first observable floating operation in one lap. -/
inductive ConversionCheck where
  | none
  | beforeEffects
  | afterEffects
  deriving BEq

structure FloatingEffects where
  check : ConversionCheck := .none
  observe : Array Nat := #[]
  observeView : Option Nat := none

def FloatingEffects.mayRefuse (effects : FloatingEffects) := effects.check != .none

def FloatingEffects.staged (effects : FloatingEffects) : Bool :=
  effects.mayRefuse || !effects.observe.isEmpty

/-- Demand survives a mask that drops no bits, or a selection that preserves
    every number and rewrites only the representation of NaN. The latter
    has to examine this very arithmetic result to choose its output. -/
private def Plan.visibleOperand? (plan : Plan p) (node : Term) : Option Value := do
  if let .binary .band a (.literal mask) := node then
    guard ((mask &&& (mask + 1)) == 0 && plan.wordCap a ≤ mask.toNat)
    return a
  -- If the differing bits are all above the value's range, undoing
  -- either XOR mask recovers every significant bit of that value.
  if let .binary .xor v (.term i) := node then
    if let some (.select _ (.literal a) (.literal b)) := plan.body.terms[i]? then
      let bits := SSA.WordFacts.through (StoredWord.ceiling (plan.wordCap v))
      if ((a ^^^ b) &&& bits) == 0 then return v
  let choice ← plan.body.maskedChoice? node
  guard (choice.other == .term choice.term)
  let .scalar op ← plan.body.terms[choice.term]? | none
  let fmt ← op.arithmeticPrecision?
  guard (changesOnlyNaNs fmt choice.mask.toNat choice.limit.toNat choice.replacement.toNat)
  return .term choice.term

/-- A final store or an input to another status-changing operation is
    consumed each lap. A word expression may discard bits or select the
    other arm. A final register writeback observes only the last lap. -/
def Plan.floatingEffects (plan : Plan p) : FloatingEffects := Id.run do
  let body := plan.body
  unless body.terms.any Term.changesFPStatus do return {}
  let mut effects : FloatingEffects := {}
  let mut used := Array.replicate body.terms.size Demand.dead
  -- A single independent stream keeps each iteration's writes live until
  -- publication. In a record, skip fields that later writes might cover.
  if let #[store] := body.stores then
    if store.window.independentWrites then
      let mut first := store.window.last.endOffset
      for (span,value) in store.fields.toList.reverse do
        if span.endOffset ≤ first then used := markTerm (.stored span.view) used value
        first := min first span.offset
  for n in [:body.terms.size] do
    let i := body.terms.size - 1 - n
    let node := body.terms[i]!
    if node.changesFPStatus then
      if effects.mayRefuse then effects := {effects with check := .afterEffects}
      else if plan.checkConversion node then effects := {effects with check := .beforeEffects}
      match used[i]! with
      | .dead => effects := {effects with observe := effects.observe.push i}
      | .stored view => effects := {effects with observeView := some view}
      | .operand => pure ()
      used := node.operands.foldl (markTerm .operand) used
    else if !(used[i]! matches .dead) then
      if let some v := plan.visibleOperand? node then used := markTerm used[i]! used v
  return effects

/-- Only emit DAG nodes that feed a guard, observable output or a reduction.
Reads with dead values still contribute their required range to the preflight. -/
def Plan.termsFor (plan : Plan p) (tests : Array Test) : Array Bool :=
  let roots := tests.toList.flatMap (fun t => [t.left,t.right]) ++
    plan.body.fields.toList.map Prod.snd ++ plan.reductions.toList.map (·.value) ++ plan.writebacks.toList.map Prod.snd
  plan.body.liveTerms roots

def Plan.usedTerms (plan : Plan p) (includeTests := true) : Array Bool :=
  plan.termsFor (if includeTests then plan.body.tests else #[])

inductive FlagFold where
  | pack (value : Value)
  | zero

private def Plan.flagFold? (plan : Plan p) : Option FlagFold := do
  guard plan.fittedReduction
  let [r] := plan.reductions.toList | none
  let .term k := r.value | none
  let .binary .shl flag (.input cursor) ← plan.body.terms[k]? | none
  guard (cursor == plan.counter && plan.wordCap flag ≤ 1)
  if r.op.packsFlags then return .pack flag
  guard (r.op == .band)
  return .zero

/-- A full prefix equal to the literal limit starts at zero. Distinct
    one-bit positions give the same packed partial for ADD, XOR and OR.
    Their intersection is zero after the first two contributions. -/
def Plan.maskReduction? (plan : Plan p) : Option (Nat × FlagFold) := do
  let .lit w := plan.limit | none
  guard ([8,16,32,64].contains w.toNat)
  return (w.toNat, ← plan.flagFold?)

def Plan.maskWidth? (plan : Plan p) : Option Nat :=
  plan.maskReduction?.map Prod.fst

end Vive.Core.Loops.Lanes
