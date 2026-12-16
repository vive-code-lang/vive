-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Traversal
import Vive.Core.Optimize.Loops.Lanes.Scan
import Vive.Core.Optimize.Loops.Lanes.Frontier
import Vive.Core.Optimize.Loops.Lanes.Widths
import Vive.Core.Optimize.Loops.Backing.Descriptor
import Vive.Core.StoredWordPlan
import Vive.Core.DeferredIndex
import Vive.Core.SlotUse

/-! Build schedules from complete laps. The constructors stay private so
changes to a plan keep its cached bounds and transfer evidence in sync. -/
namespace Vive.Core.Loops.Lanes

/-- The same extent is used for costing, separation and native emission. -/
inductive MapExtent where
  | separate
  | clipped (shortExit : Option Nat)
  | batch (width : Nat) (fromZero : Bool)
  | rows (count : Nat) (check : Option (Span × Span))
  deriving BEq

/-- Read the branch of a nominal unsigned word comparison when both
    intermediate flags are private to this test. Resumption starts at
    the original integer comparison so even the final test is replayed. -/
def headerTest? (p : CheckedProc) (head : Nat) : Option Instr := do
  let ins ← p.code[head]?
  if ins matches .step (.cmp ..) .. then return ins
  let .step (.scalar flag (.integer op (.reg i) limit)) conv _ := ins | none
  guard (op.fn == .lt && op.src == IntDomain.word.rep)
  let .step (.scalar bits (.wordOfBool src)) test _ ← p.code[conv]? | none
  let .step (.cmp .eq (.reg cond) (.lit 1)) yes no ← p.code[test]? | none
  let arity := p.decl.args.length
  let localFlag := fun s => s ≥ arity && (p.decl.locals[s-arity]?).any (·.placeHome.isNone)
  guard (flag == src && bits == cond && localFlag flag && localFlag bits)
  guard (bits != i && limit != .reg bits)
  guard (Analysis.Indexed.allArray p.code fun pc line =>
    pc == head || pc == conv || pc == test || match line with
      | .step op .. => SlotUse.disjoint flag op && SlotUse.disjoint bits op
      | _ => true)
  return .step (.cmp .lt (.reg i) limit) yes no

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
    headerTest? p header = some (.step (.cmp cmp left right) yes no)
  commitLanes : Option Nat := none
  mapExtent : MapExtent := .separate
  transfer : Option Transfer
  transfer_eq : transfer = body.transfer? counter reductions wordBounds
  checks : MapChecks
  checks_eq : checks = body.mapChecks wordBounds
  storedPrefix : Option PrefixPlan := none

/-- Storage in a packed lane can omit bits that no consumer observes.
    Forward range queries continue to describe the original Core value. -/
def Plan.laneRep (plan : Plan p) (v : Value) : WordRep :=
  match v.wordRep plan.ranges.get, v with
  | .word, .term i => if plan.fullWords.get[i]! then .word else .unsigned32
  | rep, _ => rep

@[inline] def Plan.fittedMap (plan : Plan p) : Bool := plan.checks.isFitted

theorem Plan.fitted_eq (plan : Plan p) : plan.fittedMap = plan.body.fittedMap plan.wordBounds :=
  congrArg MapChecks.isFitted plan.checks_eq

/-- Predicates still requiring group validation within the clipped prefix. -/
@[inline] def Plan.pendingTests (plan : Plan p) : Array Test := plan.checks.pending

/-- Each grouped counter is below the loop limit, so its unit
    increment cannot overflow. Other cursors can still wrap. -/
def Plan.groupTests (plan : Plan p) : Array Test :=
  plan.pendingTests.filter fun test => match test.addends? plan.body with
    | some (.input i,.literal 1) | some (.literal 1,.input i) => i != plan.counter
    | _ => !(test.left == .input plan.counter && test.acceptsUpper (UInt64.size-2))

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
    checks := body.mapChecks plan.wordBounds
    checks_eq := rfl }

/-- Try header bounds only when a constant upper limit could discharge every
    remaining test. Keep the existing widths and original plan on failure. -/
def Plan.fitInputs (plan : Plan p) (table : SlotTable p)
    (stored : StoredWord.Plan p) (retained : HeaderBounds) : Plan p := Id.run do
  if plan.fittedMap || plan.body.tests.isEmpty || plan.body.readsAfterStore then return plan
  let pending := plan.pendingTests
  if !pending.all (·.acceptsUpper 0) then return plan
  let some cap := plan.headerBounds stored retained | return plan
  let upper := plan.lapUpper table.val cap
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

private def Body.reduction? (body : Body) (slot : Nat) (value : Value) : Option Reduction := do
  let (op,left,right) ← combine? (← body.node? value)
  return ⟨slot,op,← (Value.input slot).other? left right⟩

/-- A term depends only on fixed inputs and the iteration's cursors if all its
    operands do. Floating status is observable even for a dead result. -/
private def Body.independent? (body : Body) (fixed : Nat → Bool) : Option (Value → Bool) := do
  let ok (terms : Array Bool) : Value → Bool
    | .input i => fixed i
    | .literal _ => true
    | .term k => terms[k]!
  let mut terms := #[]
  for node in body.terms do
    let independent := node.operands.all (ok terms)
    if node.changesFPStatus then guard independent
    terms := terms.push independent
  return ok terms

private def prefixCursor? (unitCursors : Array Nat) (relation : IR.WordRelation) (index limit : Arg) :
    Option (Nat × Arg) := do
  let .reg i := index | none
  guard (unitCursors.contains i)
  match relation with
  | .less | .atMost | .different => return (i,limit)
  | _ => none

/-- Untouched homes keep the input value object when the frame is copied. -/
@[inline] private def sameInput (a b : Option Value) : Bool :=
  withPtrEq a b (fun _ => a == b) (by intro h; simp [h])

private def Lap.updates (lap : Lap) (initial : Array (Option Value)) :
    Array Nat × Array Reduction × Array (Nat × Value) := Id.run do
  let mut cursors := #[]
  let mut reductions := #[]
  let mut writes := #[]
  -- A scan or reduction publishes the full scalar frame. A memory map
  -- needs only the live scalar homes when it advances to the next group.
  let fullFrame := lap.body.stores.isEmpty
  for h : i in [:initial.size] do
    let before := initial[i]
    if !fullFrame && before.isNone then continue
    let after := lap.frame[i]!
    if sameInput after before then continue
    let some v := after | continue
    match lap.body.reduction? i v with
    | some ⟨_,.add,.literal 1⟩ => cursors := cursors.push i
    | some r => reductions := reductions.push r
    | none => writes := writes.push (i,v)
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

private def Plan.normalizesPayloads (plan : Plan p) : Bool :=
  plan.body.normalizesPayloads plan.writebacks (p.occupiedAt plan.header)

/-- A selected descriptor supplies exactly one read. Fitting and
    separation use its selected length and address together. -/
private def Plan.validChoices (plan : Plan p) : Bool :=
  plan.streams.choices.isEmpty || (plan.fittedMap && plan.body.singleStore?.isSome &&
    plan.body.windows.isEmpty && plan.tables.isEmpty && plan.reductions.isEmpty &&
    !plan.body.terms.any (fun t => t matches .extent _) && (!plan.hasFloat || plan.normalizesPayloads))

private abbrev ArmPlanner (p : CheckedProc) := Option Arm → Bool → Option (Plan p × SplitTrace)

/-- Resolve each arm against the same loop header. Reads and guards depend on
    the ordinal and stable inputs. A carried update needs a reduction or
    a recognized stored prefix. -/
private def compileLap (effects : EffectPlan) (table : SlotTable p) (region : Region)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (cmp : Cmp) (left right : Arg) (yes no : Nat)
    (h : headerTest? p region.header = some (.step (.cmp cmp left right) yes no)) (helperSelected : Bool) : Option (ArmPlanner p) := do
  let head := region.header
  let taken := region.contains yes
  guard (taken != region.contains no)
  let first := if taken then yes else no
  let relation := cmp.edge taken
  let (counter,limit) ← prefixCursor? unitCursors relation left right <|>
    prefixCursor? unitCursors relation.flip right left
  let slots := table.val
  let ty := fun (i : Nat) => slots[i]!.ty
  let walk : Traversal p := {effects,table,region,first}
  let start := walk.enter unitCursors known
  let initial := start.frame
  return fun arm joinStore => do
    let (lap,decision,streams) ← walk.run? start arm (ordinal := some counter) (joinStore := joinStore)
    let unchanged := fun (i : Nat) => sameInput lap.frame[i]! initial[i]!
    let intactView := fun i => p.occupiedAt head i && (match lap.views[i]?.join with
      | some (.whole root) => root == i
      | _ => false)
    let stable : ConditionInput → Bool
      | .word (.lit _) => true
      | .word (.reg i) => p.occupiedAt head i && unchanged i
      | .extent i => intactView i
    let stableTest := fun (t : Condition) => stable t.left && stable t.right
    guard (decision.cases.all (stableTest ·.1) && streams.choices.all (stableTest ·.test))
    let (cursors,reductions,writes) := lap.updates initial
    guard (cursors.contains counter)
    let fixedOrigin := fun i => unchanged i && !cursors.contains i
    let spans := lap.body.requiredSpans
    guard (spans.all fun s => cursors.contains s.cursor &&
      s.base.all fun
        | .word c => fixedOrigin c.axis
        | .cell i _ => fixedOrigin i
        | .extent view => intactView view)
    if let .reg i := limit then guard (unchanged i)
    let ok ← lap.body.independent? (fun i => unchanged i || cursors.contains i)
    let scan : Option PrefixPlan ←
      if writes.all (fun w => ok w.2) && reductions.all (fun r => ok r.value) &&
          lap.body.tests.all (fun t => ok t.left && ok t.right) &&
          lap.body.fields.all (fun (_,v) => ok v) then pure none
      else do
        guard (!streams.fitsPresence && streams.choices.isEmpty)
        match writes,reductions with
        | #[],#[r] =>
          guard (ok r.value)
          let some (.term site) := lap.frame[r.slot]! | none
          (some ∘ PrefixPlan.packed) <$> lap.body.storedPrefix? cursors r site
        | #[(slot,.term site)],#[] => some <$> lap.body.modularPrefix? cursors slot site counter helperSelected
        | _,_ => none
    guard (!lap.body.stores.isEmpty || !reductions.isEmpty || !lap.body.tests.isEmpty)
    let body := lap.body
    let bounds := deferredIndex fun _ => body.upperBounds
    let tables ← body.tableExtents? bounds ty ok
    let ranges := deferredIndex fun _ => body.wordRanges bounds.get
    let plan : Plan p := {
      header := head, counter, limit, body, cursors, reductions, writebacks := writes,
      tables, origins := {}, expandedInstructions := start.mapperSteps - lap.mapperSteps, streams,
      testAt := ⟨cmp,left,right,yes,no,h⟩, storedPrefix := scan,
      wordBounds := bounds, bounds_eq := rfl, ranges, ranges_eq := rfl,
      fullWords := Thunk.mk fun _ => body.fullWords ranges.get reductions writes, full_eq := rfl,
      transfer := body.transfer? counter reductions bounds, transfer_eq := rfl,
      checks := body.mapChecks bounds, checks_eq := rfl }
    -- Only direct cursor reads, stores and their address sums share the
    -- byte-copy proof. Other typed accesses keep their checked schedules.
    if spans.any (fun s => (ty s.view).isTypedView) then
      guard (plan.transfer.isSome && region.members.all fun pc => match p.code[pc]! with
        | .step (.byteLoad _ _ i .u8) .. => i == .reg counter
        | .step (.bin .add _ a b) .. => a == .reg counter || b == .reg counter
        | .step (.byteStore _ _ _ .u8) .. | .step (.cmp ..) .. | .jump .. => true
        | _ => false)
    if body.reads.isEmpty then guard plan.packedWord?.isSome
    if scan.isSome then guard tables.isEmpty
    return (plan,decision)

private def prepareArms? (effects : EffectPlan) (table : SlotTable p) (region : Region)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (helperSelected := false) : Option (ArmPlanner p) :=
  match h : headerTest? p region.header with
  | some (.step (.cmp cmp left right) yes no) => compileLap effects table region unitCursors known cmp left right yes no h helperSelected
  | _ => none

def compile? (effects : EffectPlan) (p : CheckedProc) (region : Region)
    (unitCursors : Array Nat) (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let plan ← prepareArms? effects p.slotTable region unitCursors known
  ((plan none false).map Prod.fst).filter Plan.validChoices

structure Split (p : CheckedProc) where
  private mk ::
  branches : List (Condition × Plan p)
  fallback : Plan p

def Split.arms (s : Split p) : List (Plan p) :=
  s.branches.map Prod.snd ++ [s.fallback]

abbrev Choice (p : CheckedProc) := Plan p ⊕ Split p

def Choice.arms (v : Choice p) := Sum.elim (fun p => [p]) Split.arms v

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
  (inline (value.range plan.ranges.get.facts)).upper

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

/-- A complete clipped map can exit directly when the next lap must
    refuse before any observable write. Its checked scale and first
    read share the same refusal and write only a temporary offset. -/
private def Plan.shortField? (plan : Plan p) (upper : Nat) : Option Nat := do
  let #[s] := plan.body.reads | none
  guard (s.cursor == plan.counter && s.divisor == 1 && s.offset == 0 && s.base.isNone &&
    s.layout.bytes ≤ s.scale && s.scale ≤ StoredWord.wordMax && p.occupiedAt plan.header s.view &&
    plan.body.requiredSpans.all (· == s))
  let .step (.cmp .lt (.reg i) stop) start _ ← p.code[plan.header]? | none
  guard (i == plan.counter && stop == plan.limit)
  let .step (.cmp .le (.reg j) (.lit top)) mul bad ← p.code[← p.followJumps? start]? | none
  -- Only price this as a replacement when the scale can still refuse.
  guard (top.toNat + 1 < upper)
  let .step (.bin .mul d a b) read _ ← p.code[mul]? | none
  let .step (.byteLoad _ view (.reg at_) layout) _ fail ← p.code[read]? | none
  let k : Arg := .lit s.scale.toUInt64
  guard (i == j && top.toNat == StoredWord.wordMax / s.scale &&
    ((a == .reg i && b == k) || (a == k && b == .reg i)) &&
    d == at_ && d >= p.decl.args.length && view == s.view && layout == s.layout &&
    fail == bad && (p.code[bad]? matches some (.ret false)))
  return bad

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
  if !single then
    if let some bad := plan.shortField? upper then return .clipped (some bad)
  unless plan.body.requiredSpans.all (fun s =>
      s.cursor == plan.counter && s.contiguous && s.base.isNone && s.offset == 0 &&
      [1,2,4,8].contains s.layout.bytes && p.occupiedAt plan.header s.view) do return .separate
  return if single then .batch width (upper == width) else .clipped none

private def uniformSite (p : CheckedProc) (pc : Nat) : Bool :=
  match p.code[pc]? with
  | some (.step (.len ..) ..) => true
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
def compileChoice? (effects : EffectPlan) (table : SlotTable p) (region : Region)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (stored : StoredWord.Plan p)
    (retained : HeaderBounds) (admit : RowAdmission) (helperSelected := false) : Option (Choice p) := do
  let prepare ← prepareArms? effects table region unitCursors known helperSelected
  let members := region.members
  let make := fun selected joinStore => do
    let (plan,condition) ← prepare selected joinStore
    let plan := plan.fitInputs table stored retained
    guard plan.validChoices
    plan.accept
    return ({plan with mapExtent := plan.chooseExtent stored admit},condition)
  let arm := fun selected => make selected false
  if pairedStores p members then
    if let some (plan,_) := make none true then
      if plan.storedPrefix.any PrefixPlan.sharedPublication then
        return .inl plan
  let uniform : Option (Plan p) := do
    guard (members.any (uniformSite p))
    return (← arm none).1
  if let some plan := uniform then
    if !plan.streams.fitsPresence && plan.streams.choices.isEmpty then return .inl plan
  let alternatives : Option (Choice p) := do
    let (fallback,tests) ← arm (some .fallback)
    if tests.isEmpty then return .inl (uniform.getD fallback)
    guard (fallback.fittedMap || fallback.storedPrefix.isSome)
    let many := tests.cases.size > 1
    if many then guard (uniform.isNone && fallback.pointMap)
    let budget := Lap.allowance (members.size + table.val.size)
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

/-- Ordered maps need no alias solve. Group validation and independent packed
    maps can avoid a runtime envelope test when custody proves separation. -/
def Plan.needsBacking (plan : Plan p) : Bool :=
  plan.transfer.isNone && !plan.body.stores.isEmpty &&
    (!plan.fittedMap || plan.hasFloat || plan.storedPrefix.isSome || plan.stridedMapCandidate ||
      (plan.mapExtent matches .batch ..) || plan.splitsWords)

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
  let mut origins : Std.HashMap Nat Backing := {}
  for view in views do
    if let some b := backing.byteViewAt? plan.header view then origins := origins.insert view b
  return {plan with origins}

def Split.withBacking (s : Split p) (backing : Backings p) : Split p :=
  let attach := fun (plan : Plan p) => plan.withBacking backing (s.branches.length > 1)
  ⟨s.branches.map (fun (t,p) => (t,attach p)), attach s.fallback⟩

/-- Plans for a literal supplied to a helper by an invariant scalar.
    Each option can retain its usual choice of publication expression. -/
structure CallChoices (p : CheckedProc) where
  selector : Nat
  variants : Array (UInt64 × Choice p)

def CallChoices.arms (choices : CallChoices p) :=
  choices.variants.toList.flatMap (fun v => Choice.arms v.2)

def CallChoices.withBacking (choices : CallChoices p) (backing : Backings p) : CallChoices p :=
  {choices with variants := choices.variants.map fun (key,v) =>
    (key, v.map (fun p => p.withBacking backing) (fun s => s.withBacking backing))}

/-- Only emit DAG nodes that feed a guard, observable output or a reduction.
Reads with dead values still contribute their required range to the preflight. -/
def Plan.termsFor (plan : Plan p) (tests : Array Test) : Array Bool :=
  plan.body.closeTerms (plan.body.rootTerms tests plan.reductions plan.writebacks)

def Plan.usedTerms (plan : Plan p) (includeTests := true) : Array Bool :=
  plan.termsFor (if includeTests then plan.body.tests else #[])

inductive FlagFold where
  | pack (value : Value)
  | zero

private def Plan.flagFold? (plan : Plan p) : Option FlagFold := do
  guard plan.fittedReduction
  let #[r] := plan.reductions | none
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
