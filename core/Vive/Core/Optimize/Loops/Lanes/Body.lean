-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Helpers
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Optimize.Loops.Lanes.Widths
import Vive.Core.Optimize.Loops.Lanes.Frontier

namespace Vive.Core.Loops.Lanes

/-- A group enters at the source test and rejoins that same test with the
last completed lap's values. Its span and predicate guards dominate the
first write. A scalar tail executes the source test and the source body. -/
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
  separated : List (Nat × SeparationScope)
  expandedInstructions : Nat
  testAt : ∃ cmp left right yes no,
    p.code[header]? = some (.step (.cmp cmp left right) yes no)
  vectorBytes : Nat := 16
  commitLanes : Option Nat := none

/-- One physical group of the widest accessed element. A checked transaction
    may commit a smaller prefix or several vectors before its scalar replay.
    Fixed-width native lowering supports registers through 512 bits. -/
def Plan.vectorWidth (plan : Plan p) : Nat :=
  let written := plan.body.store.elim 1 (fun out => out.1.layout.bytes)
  let elem := plan.body.reads.foldl (fun n span => max n span.layout.bytes) written
  max 1 (min 64 plan.vectorBytes / elem)

def Plan.groupWidth (plan : Plan p) : Nat :=
  plan.commitLanes.getD plan.vectorWidth

def Plan.withBatch (plan : Plan p) (vectorBytes : Nat) (requested : Option Nat) : Plan p :=
  let p := {plan with vectorBytes}
  {p with commitLanes := requested.map fun n => max 1 (min n (2*p.vectorWidth))}

/-- A read-only lap with total scalar terms and modular reductions can run
    over the entire fitted prefix. The checked header resumes at the first
    unfitted iteration. Fallible lane predicates need a group commit point. -/
def Plan.fittedReduction (plan : Plan p) : Bool :=
  plan.body.store.isNone && plan.body.tests.isEmpty && !plan.reductions.isEmpty

def Reduction.upper (r : Reduction) (plan : Plan p) : Nat :=
  StoredWord.argBound plan.wordBounds.get (Value.boundArg plan.wordBounds.get r.value)

/-- A modular XOR retains the operand width at every length. A narrow sum
needs enough headroom for all contributions before flushing to the word. -/
def Reduction.lapLimit? (r : Reduction) (plan : Plan p) (bits : Nat) : Option Nat :=
  let cap := r.upper plan
  if r.op == .add && bits < 64 && cap != 0 then some ((2^bits-1)/cap) else none

private def reduction? (body : Body) (slot : Nat) : Value → Option Reduction
  | .term k => do
    let .binary op left right ← body.terms[k]? | none
    let operation ← match op with
      | .add => some Combine.add | .xor => some .xor | _ => none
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

/-- Interpret original checked operations along a complete backedge, preserving
slot identity through copies. The lap's final transfer must make every read
and guard a function of the ordinal and stable inputs. Independent reductions
are the only additional loop-carried words that a group can update. -/
private def compileLap (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) (known : List (Nat × UInt64)) (cmp : Cmp) (left right : Arg) (yes no : Nat)
    (h : p.code[head]? = some (.step (.cmp cmp left right) yes no)) : Option (Plan p) := do
  let inside := fun pc => members.binSearchContains pc (· < ·)
  let taken := inside yes
  guard (taken != inside no)
  let first := if taken then yes else no
  let relation := cmp.edge taken
  let (counter,limit) ← prefixCursor? unitCursors relation left right <|>
    prefixCursor? unitCursors relation.flip right left
  let slots := p.decl.slots.toArray
  let ty := fun (i : Nat) => slots[i]!.ty
  let initial := slots.mapIdx fun i s =>
    if s.ty.isScalar then some ((known.lookup i).elim (.input i) Value.literal) else none
  let views := slots.mapIdx fun i s => if s.ty == .bytes || s.ty == .mutbytes then some i else none
  -- Bound the expanded callees across the whole lap, including repeated
  -- visits to the same acyclic helper from distinct call sites.
  let mut lap : Lap := ⟨{},initial,views,unitCursors,64 + 4 * members.size⟩
  let mut pc := first
  for _ in [:members.size] do
    if pc == head then break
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
      else return ← none
    | .step (.call name _ actuals []) next _ =>
      lap ← Helpers.expand effects name lap actuals
      pc := next
    | .step op next _ =>
      lap ← lap.primitive ty op
      pc := next
    | _ => return ← none
  guard (pc == head && !lap.body.reads.isEmpty)
  let mut cursors := #[]
  let mut reductions := #[]
  let mut writes := #[]
  for i in [:slots.size] do
    if lap.frame[i]! == initial[i]! then continue
    let some v := lap.frame[i]! | continue
    if increment lap.body i v then cursors := cursors.push i
    else if let some r := reduction? lap.body i v then reductions := reductions.push r
    else writes := writes.push (i,v)
  guard (cursors.contains counter)
  let spans := lap.body.reads.toList ++ lap.body.store.toList.map Prod.fst
  guard (spans.all fun s => cursors.contains s.cursor &&
    s.base.all fun b => lap.frame[b]! == initial[b]! && !cursors.contains b)
  let fixed := fun (i : Nat) => lap.frame[i]! == initial[i]! || cursors.contains i
  if let .reg i := limit then guard (lap.frame[i]! == initial[i]!)
  let terms := independent lap.body fixed
  for i in [:lap.body.terms.size] do
    if lap.body.terms[i]!.changesFPStatus then guard terms[i]!
  let ok := fun | Value.input i => fixed i | .literal _ => true | .term k => terms[k]!
  guard (writes.all (fun w => ok w.2) && reductions.all (fun r => ok r.value) &&
    lap.body.tests.all (fun t => ok t.left && ok t.right) &&
    lap.body.store.all (fun (_,v) => ok v))
  guard (lap.body.store.isSome || !reductions.isEmpty || !lap.body.tests.isEmpty)
  let body := lap.body
  return ⟨head,counter,limit,body,Thunk.mk (fun _ => body.upperBounds),rfl,Thunk.mk (fun _ => body.wordRanges),rfl,cursors,reductions,writes,[],64+4*members.size-lap.mapperSteps,⟨cmp,left,right,yes,no,h⟩,16,none⟩

def compile? (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) (known : List (Nat × UInt64) := []) : Option (Plan p) :=
  match h : p.code[head]? with
  | some (.step (.cmp cmp left right) yes no) => compileLap effects p head members unitCursors known cmp left right yes no h
  | _ => none

def Plan.wordCap (plan : Plan p) (value : Value) : Nat :=
  (value.range plan.ranges.get.facts).upper

def Plan.signed32 (plan : Plan p) (value : Value) : Bool :=
  (value.range plan.ranges.get.facts).radius < 2^31

def Plan.hasFloat (plan : Plan p) : Bool :=
  plan.body.terms.any fun term => match term with | .scalar _ => true | _ => false

def Plan.supportsRust (plan : Plan p) : Bool :=
  plan.body.store.isNone && !plan.hasFloat && plan.body.reads.all (·.unitByte)

def Plan.spans (plan : Plan p) : List Span :=
  (plan.body.reads.toList ++ plan.body.store.toList.map Prod.fst).eraseDups

/-- With every data test proved, the complete fitted prefix can execute in
source order. This keeps forward propagation through overlapping views and
also exposes a conventional counted map to the downstream compiler. -/
def Test.fitted (test : Test) (bounds : StoredWord.Bounds) : Bool :=
  let cap := StoredWord.argBound bounds (test.left.boundArg bounds)
  match test.takeTrue, test.cmp, test.right with
  | true, .le, .literal n => cap ≤ n.toNat
  | true, .lt, .literal n => cap < n.toNat
  | _, _, _ => false

def Plan.fittedMap (plan : Plan p) : Bool :=
  plan.body.store.isSome && !plan.body.readsAfterStore && plan.body.tests.all (·.fitted plan.wordBounds.get)

/-- Independent integer lanes can write a strided field only when successive
    destinations are disjoint. Source/destination overlap is checked separately. -/
def Plan.stridedMapCandidate (plan : Plan p) : Bool :=
  plan.body.store.any fun (dst,_) =>
    dst.independentWrites && plan.reductions.isEmpty &&
    (!dst.unitByte || plan.body.reads.any fun src => !src.unitByte) &&
    !plan.hasFloat && plan.fittedMap

/-- Ordered maps need no alias solve. Group validation and independent packed
    maps can avoid a runtime envelope test when custody proves separation. -/
def Plan.needsBacking (plan : Plan p) : Bool :=
  plan.body.store.isSome && (!plan.fittedMap || plan.hasFloat || plan.stridedMapCandidate)

def Plan.needsSeparation (plan : Plan p) (view : Nat) (admitted : Bool) : Bool :=
  match plan.separated.lookup view with
  | some .always => false
  | some .admitted => !admitted
  | none => true

def Plan.withBacking (plan : Plan p) (backing : Backings p) : Plan p := Id.run do
  unless plan.needsBacking do return plan
  let some (dst,_) := plan.body.store | return plan
  let mut separated : List (Nat × SeparationScope) := []
  for src in (plan.body.reads.toList.map (·.view)).eraseDups do
    let separation := fun admitted => backing.separationAt plan.header admitted src dst.view
    if separation false == .proved then separated := (src, .always) :: separated
    else if separation true == .proved then separated := (src, .admitted) :: separated
  return {plan with separated}

/-- Only emit DAG nodes that feed a guard, observable output or a reduction.
Reads with dead values still contribute their required range to the preflight. -/
def Plan.usedTerms (plan : Plan p) (includeTests := true) : Array Bool := Id.run do
  let mark := fun (used : Array Bool) v => match v with
    | Value.term i => used.set! i true | _ => used
  let tests := if includeTests then plan.body.tests.toList else []
  let roots := tests.flatMap (fun t => [t.left,t.right]) ++
    plan.body.store.toList.map Prod.snd ++ plan.reductions.toList.map (·.value) ++ plan.writebacks.toList.map Prod.snd
  let mut used := roots.foldl mark (Array.replicate plan.body.terms.size false)
  -- Floating arithmetic can set the admitted FP environment even when no
  -- register observes its result bits.
  for i in [:used.size] do
    if plan.body.terms[i]!.changesFPStatus then used := used.set! i true
  for n in [:used.size] do
    let i := used.size - 1 - n
    if used[i]! then
      used := plan.body.terms[i]!.operands.foldl mark used
  return used

end Vive.Core.Loops.Lanes
