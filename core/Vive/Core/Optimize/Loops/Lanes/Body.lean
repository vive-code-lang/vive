-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR
import Vive.Core.IR.Comparison
import Vive.Core.StoredWordPlan
import Vive.Core.Optimize.Loops.Backing

/-! Symbolic execution of one successful lap. A failed predicate resumes the
original lap before any of its observable writes. Expression references point
backwards into a compact DAG, so copies and shared subexpressions stay cheap. -/
namespace Vive.Core.Loops.Lanes

def groupWidth : Nat := 16

inductive Value where
  | literal (word : UInt64)
  | input (slot : Nat)
  | term (index : Nat)
  deriving BEq, Inhabited, Repr

structure Span where
  view : Nat
  cursor : Nat
  offset : Nat := 0
  deriving BEq, Inhabited, Repr

/-- Every lane accepted by the subtraction-based range guard is a
mathematical index inside the actual view, including a nonzero displacement. -/
theorem Span.lane_fits (span : Span) {base extent width lane : Nat}
    (fits : width ≤ extent - base - span.offset) (active : lane < width) :
    base + span.offset + lane < extent := by omega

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

inductive Term where
  | readByte (span : Span)
  | extent (view : Nat)
  | binary (op : Bin) (left right : Value)
  | select (test : Test) (yes no : Value)
  deriving Inhabited, Repr

inductive Combine where
  | add | xor
  deriving BEq, Repr

def Combine.binary : Combine → Bin
  | .add => .add | .xor => .xor

structure Reduction where
  slot : Nat
  op : Combine
  value : Value
  deriving Repr

/-- A backing proof is either independent of the export ABI or relies on
the byte-loan admission performed by that entry. -/
inductive SeparationScope where
  | always | admitted
  deriving BEq, Repr

structure Body where
  terms : Array Term := #[]
  tests : Array Test := #[]
  reads : Array Span := #[]
  store : Option (Span × Value) := none
  readsAfterStore : Bool := false
  deriving Inhabited, Repr

/-- Original word inputs are unconstrained. The existing Core word bound
transfer also applies to the acyclic lane DAG. -/
def Value.boundArg (bounds : StoredWord.Bounds) : Value → Arg
  | .literal n => .lit n
  | .input _ => .reg bounds.size
  | .term k => .reg k

def Term.upperBound (bounds : StoredWord.Bounds) : Term → Nat
  | .readByte _ => 255
  | .extent _ => StoredWord.wordMax
  | .binary op x y => StoredWord.binBound bounds op (x.boundArg bounds) (y.boundArg bounds)
  | .select _ yes no => max (StoredWord.argBound bounds (yes.boundArg bounds))
                            (StoredWord.argBound bounds (no.boundArg bounds))

def Body.upperBounds (body : Body) : StoredWord.Bounds :=
  body.terms.foldl (fun bounds node => bounds.push (StoredWord.encode (node.upperBound bounds))) #[]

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
  cursors : Array Nat
  reductions : Array Reduction
  writebacks : Array (Nat × Value)
  separated : List (Nat × SeparationScope)
  testAt : ∃ cmp left right yes no,
    p.code[header]? = some (.step (.cmp cmp left right) yes no)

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

private structure Lap where
  body : Body := {}
  frame : Array (Option Value)
  mapperSteps : Nat

private def Lap.read (lap : Lap) : Arg → Option Value
  | .lit n => some (.literal n)
  | .reg i => lap.frame[i]?.join

private def Lap.bind (lap : Lap) (slot : Nat) (v : Option Value) : Lap :=
  {lap with frame := lap.frame.set! slot v}

private def Lap.term (lap : Lap) (slot : Nat) (node : Term) : Lap :=
  {lap.bind slot (some (.term lap.body.terms.size)) with
    body := {lap.body with terms := lap.body.terms.push node}}

private def Lap.test (lap : Lap) (cmp : Cmp) (x y : Arg) (yes : Bool) : Option Lap := do
  let t := ⟨cmp, ← lap.read x, ← lap.read y, yes⟩
  return {lap with body := {lap.body with tests := lap.body.tests.push t}}

private def supported : Bin → Bool
  | .add | .sub | .mul | .band | .bor | .xor | .shl | .shr => true
  | _ => false

private def scalar (lap : Lap) (ty : Nat → Ty) : Op → Option Lap
  | .set d x => do return lap.bind d (← lap.read x)
  | .bin op d x y => do
    guard (supported op)
    return lap.term d (.binary op (← lap.read x) (← lap.read y))
  | .select cmp d x y a b => do
    return lap.term d (.select ⟨cmp,← lap.read x,← lap.read y,true⟩ (← lap.read a) (← lap.read b))
  | .move i d => do
    guard (ty i == .word || ty i == .octet)
    let v ← lap.read (.reg i)
    return (lap.bind i none).bind d v
  | .clear i | .drop i => do
    guard (ty i == .word || ty i == .octet)
    return lap.bind i none
  | _ => none

private def address (lap : Lap) (view : Nat) (index : Arg) : Option Span := do
  match ← lap.read index with
  | .input i => return ⟨view,i,0⟩
  | .term k =>
    match ← lap.body.terms[k]? with
    | .binary .add (.input i) (.literal n) | .binary .add (.literal n) (.input i) =>
      return ⟨view,i,n.toNat⟩
    | _ => none
  | _ => none

/-- Follow one pure, successful callee path. Only comparisons whose other
edge returns refusal can be deferred to scalar replay. The caller's other
actuals and its callee's private locals remain distinct. -/
private def mapper (effects : EffectPlan) : Nat → List String → String → Lap → List Nat → Option Lap
  | 0, _, _, _, _ => none
  | depth+1, active, name, caller, args => do
    guard (!active.contains name && caller.mapperSteps != 0)
    let callee ← effects.procedure? name
    guard (callee.decl.foreignSymbol.isNone && args.Nodup && args.length == callee.decl.args.length)
    let slots := callee.decl.slots.toArray
    guard (slots.all fun s => s.ty == .word || s.ty == .octet)
    unless active.isEmpty do
      let summary := effects.summary name args.length
      guard (summary.pure && !summary.mayFault && !summary.mayDiverge)
    let ty := fun (i : Nat) => slots[i]!.ty
    let mut state := {caller with frame := Array.replicate slots.size none}
    for (a,j) in args.zipIdx do
      if slots[j]!.live then state := state.bind j (← caller.read (.reg a))
    let mut pc := 0
    for _ in [:callee.code.size] do
      guard (state.mapperSteps != 0)
      state := {state with mapperSteps := state.mapperSteps - 1}
      match ← callee.code[pc]? with
      | .ret false | .fault => return ← none
      | .ret true =>
        let mut result := {caller with body := state.body, mapperSteps := state.mapperSteps}
        for (a,j) in args.zipIdx do
          result := result.bind a (if callee.decl.liveOnExit true slots[j]! then state.frame[j]! else none)
        return result
      | .jump dst => pc := dst
      | .step (.cmp cmp x y) yes no =>
        if yes == no then pc := yes
        else if callee.code[no]? matches some (.ret false) then
          state ← state.test cmp x y true
          pc := yes
        else if callee.code[yes]? matches some (.ret false) then
          state ← state.test cmp x y false
          pc := no
        else return ← none
      | .step (.call child _ actuals []) yes _ =>
        state ← mapper effects depth (name :: active) child state actuals
        pc := yes
      | .step op yes _ =>
        state ← scalar state ty op
        pc := yes
    none

private def lapStep (effects : EffectPlan) (lap : Lap) (ty : Nat → Ty) : Op → Option Lap
  | .byteLoad d view index .u8 | .octetLoad d view index .u8 => do
    guard (ty view == .bytes || ty view == .mutbytes)
    let span ← address lap view index
    let next := lap.term d (.readByte span)
    return {next with body := {next.body with
      reads := next.body.reads.push span
      readsAfterStore := next.body.readsAfterStore || next.body.store.isSome}}
  | .len d view => do
    guard (ty view == .bytes || ty view == .mutbytes)
    return lap.term d (.extent view)
  | .byteStore view index val .u8 => do
    guard (lap.body.store.isNone)
    let s ← address lap view index
    let v ← lap.read val
    let body := {lap.body with store := some (s,v), tests := lap.body.tests.push ⟨.le,v,.literal 255,true⟩}
    return {lap with body}
  | .call name _ args [] => mapper effects lap.mapperSteps [] name lap args
  | op => scalar lap ty op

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
    out := out.push (match node with
      | .readByte _ | .extent _ => true
      | .binary _ x y => ok x && ok y
      | .select t a b => ok t.left && ok t.right && ok a && ok b)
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
    (unitCursors : Array Nat) (cmp : Cmp) (left right : Arg) (yes no : Nat)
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
    if s.ty == .word || s.ty == .octet then some (Value.input i) else none
  -- Bound the expanded callees across the whole lap, including repeated
  -- visits to the same acyclic helper from distinct call sites.
  let mut lap : Lap := ⟨{},initial,64 + 4 * members.size⟩
  let mut pc := first
  for _ in [:members.size] do
    if pc == head then break
    guard (inside pc)
    match ← p.code[pc]? with
    | .jump dst => pc := dst
    | .step (.cmp c x y) next other =>
      if next == other then pc := next
      else if inside next && !inside other then
        lap ← lap.test c x y true
        pc := next
      else if inside other && !inside next then
        lap ← lap.test c x y false
        pc := other
      else return ← none
    | .step op next _ =>
      lap ← lapStep effects lap ty op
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
  guard (spans.all fun s => cursors.contains s.cursor)
  let fixed := fun (i : Nat) => lap.frame[i]! == initial[i]! || cursors.contains i
  if let .reg i := limit then guard (lap.frame[i]! == initial[i]!)
  let terms := independent lap.body fixed
  let ok := fun | Value.input i => fixed i | .literal _ => true | .term k => terms[k]!
  guard (writes.all (fun w => ok w.2) && reductions.all (fun r => ok r.value) &&
    lap.body.tests.all (fun t => ok t.left && ok t.right) &&
    lap.body.store.all (fun (_,v) => ok v))
  guard (lap.body.store.isSome || !reductions.isEmpty || !lap.body.tests.isEmpty)
  let body := lap.body
  return ⟨head,counter,limit,body,Thunk.mk (fun _ => body.upperBounds),rfl,cursors,reductions,writes,[],⟨cmp,left,right,yes,no,h⟩⟩

def compile? (effects : EffectPlan) (p : CheckedProc) (head : Nat) (members : Array Nat)
    (unitCursors : Array Nat) : Option (Plan p) :=
  match h : p.code[head]? with
  | some (.step (.cmp cmp left right) yes no) => compileLap effects p head members unitCursors cmp left right yes no h
  | _ => none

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

def Plan.needsSeparation (plan : Plan p) (view : Nat) (admitted : Bool) : Bool :=
  match plan.separated.lookup view with
  | some .always => false
  | some .admitted => !admitted
  | none => true

def Plan.withBacking (plan : Plan p) (backing : Backings p) : Plan p := Id.run do
  if plan.fittedMap then return plan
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
  for n in [:used.size] do
    let i := used.size - 1 - n
    if used[i]! then
      match plan.body.terms[i]! with
      | .binary _ x y => used := mark (mark used x) y
      | .select t a b => used := [t.left,t.right,a,b].foldl mark used
      | _ => pure ()
  return used

end Vive.Core.Loops.Lanes
