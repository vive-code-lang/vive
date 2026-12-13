-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow
import Vive.Core.Optimize.ArithmeticRegion.Window
import Vive.Core.Optimize.ArithmeticRegion.Ordered
import Vive.Core.Optimize.EffectPlan

/-! Plan a structured worker whose arithmetic explicitly permits evaluation in
    the enclosing loop. Shapes are checked before execution, so a refusal
    can re-enter the checked worker without repeating any effects. -/
namespace Vive.Core.Optimizer.ArithmeticRegion

/-- Eligibility depends on the arithmetic policy at a call site, even if
    two declarations have identical arguments, results and formulas. -/
private inductive Callee where
  | admitted (leaf : Leaf)
  | unsupportedExpression
  | scalarBoundary
  deriving Inhabited

private def Callee.requestsRegion : Callee → Bool
  | .admitted (.expression ..) | .unsupportedExpression => true
  | _ => false

structure Context where
  private calls : Std.HashMap String Callee

def Context.ofProcs? (procs : List CheckedProc) : Option Context := Id.run do
  let mut calls := {}
  let mut enabled := false
  for p in procs do
    let some (.ambient op) := p.decl.nativeLeaf | continue
    let callee : Callee := match Leaf.ofAmbient? op with
      | some leaf => .admitted leaf
      | none => match op with
        | .expressionCall _ _ .region | .expressionCall _ _ .orderedRegion => .unsupportedExpression
        | _ => .scalarBoundary
    enabled := enabled || callee.requestsRegion
    calls := calls.insert p.decl.name callee
  return if enabled then some ⟨calls⟩ else none

inductive Element where
  | constant (index : UInt64)
  | scaled (producer : Nat)
  deriving Inhabited

structure Loop where
  head : Nat
  before : Array Nat
  test : Nat
  positive : Bool
  first : Nat
  exit : Nat
  rankSlot : Nat
  window : Option Window := none
  deriving Inhabited

inductive Body where
  | step (pc : Nat)
  | branch (pc : Nat) (yes no : Array Body)
  | loop (shape : Loop) (body : Array Body)
  deriving Inhabited

structure Plan where
  body : Array Body
  /-- Width of a word holding sample bits. Zero denotes integer geometry. -/
  payload : Array Nat
  elements : Array (Option Element)
  scales : Array (Option Scale)
  lengths : Array Bool
  calls : Array (Option Leaf)
  order : Ordered.Schedule
  checks : Array (List Check)

private def edges (code : Array Instr) := code.map fun
  | .jump next => [next]
  | .step (.cmp ..) yes no => if yes == no then [yes] else [yes,no]
  | .step _ yes _ => [yes]
  | _ => []

private def postdominators (succ : Array (List Nat)) (reachable : Array Nat) : Array Nat := Id.run do
  let exit := succ.size
  let mut forward := succ.push []
  let mut back := Array.replicate (exit+1) []
  for pc in reachable do
    if succ[pc]!.isEmpty then forward := forward.set! pc [exit]
    for dst in forward[pc]! do back := back.modify dst (pc :: ·)
  return Vive.ControlFlow.immediateDominators back forward exit

private def inputs (a b : Arg) : List Nat :=
  [a,b].filterMap fun | .reg i => some i | _ => none

private def loopShape? (code : Array Instr) (r : Vive.ControlFlow.NaturalLoop)
    (rank : Array Nat) (phis : List Nat) (slots : Array Slot) : Option Loop := do
  let mut pc := r.header
  let mut before := #[]
  while true do
    let .step op yes no := code[pc]! | return ← none
    if let .cmp _ a b := op then
      let positive := r.covers rank[yes]!
      guard (positive != r.covers rank[no]!)
      let mut needed : Std.HashSet Nat := .ofList (inputs a b)
      for prior in before.reverse do
        match code[prior]! with
        | .step (.bin _ d x y) .. => if needed.contains d then
            needed := (inputs x y).foldl (·.insert ·) (needed.erase d)
        | .step (.set d (.reg x)) .. => if needed.contains d then needed := (needed.erase d).insert x
        | _ => pure ()
      let rankSlot ← phis.find? fun i => slots[i]!.ty == .word && needed.contains i
      return ⟨r.header,before,pc,positive,if positive then yes else no,if positive then no else yes,rankSlot,none⟩
    guard (yes > pc && r.covers rank[yes]!)
    guard (op matches .set .. | .bin .. | .len .. | .clear .. | .drop ..)
    before := before.push pc
    pc := yes
  none

private abbrev Builder := StateT (Array Bool) Option

private def mark (pc : Nat) : Builder Unit := do
  if (← get)[pc]! then failure
  modify (·.set! pc true)

/-- Reconstruct control from checked successors. A shared or unstructured
    block fails admission instead of duplicating its effects. -/
private partial def structureFrom (code : Array Instr) (loops : Array (Option Loop))
    (joins : Array Nat) (window : Loop → Array Body → Option Window) (start stop : Nat) : Builder (Array Body) := do
  let mut pc := start
  let mut body := #[]
  while pc != stop && pc != code.size do
    if let some loop := loops[pc]! then
      for site in loop.before do mark site
      mark loop.test
      let inside ← structureFrom code loops joins window loop.first loop.head
      body := body.push (.loop {loop with window := window loop inside} inside)
      pc := loop.exit
    else
      mark pc
      match code[pc]! with
      | .jump target => pc := target
      | .step (.cmp ..) yes no =>
        if yes == no then pc := yes
        else
          let join := joins[pc]!
          let left ← structureFrom code loops joins window yes join
          let right ← structureFrom code loops joins window no join
          body := body.push (.branch pc left right)
          pc := join
      | .step _ yes _ => body := body.push (.step pc); pc := yes
      | .ret _ => body := body.push (.step pc); pc := code.size
      | .fault => failure
  return body

private def element? (p : CheckedProc) (pc : Nat) (index : Arg) (n : Nat) :
    Option (Element × Option (Nat × Scale)) := do
  let .reg i := index | let .lit value := index | none
                        guard (value % n.toUInt64 == 0)
                        return (.constant (value / n.toUInt64), none)
  let some (.result producer home true) := p.graph.valueAt? pc i | none
  guard (home == i)
  let .step (.bin op _ a b) .. := p.code[producer]! | none
  let x ← match op,a,b with
    | .mul, x, .lit w => if w == n.toUInt64 then some x else none
    | .mul, .lit w, x => if w == n.toUInt64 then some x else none
    | .shl, x, .lit w => if w == (Nat.log2 n).toUInt64 then some x else none
    | _,_,_ => none
  return (.scaled producer, some (producer,⟨x,n⟩))

private def validFrame (p : Proc) : Bool :=
  let yes := Std.HashSet.ofList p.yes
  let no := Std.HashSet.ofList p.no
  let scalar := fun t : Ty => t matches .word | .fp _
  p.args.all (fun s => if s.live then scalar s.ty || s.ty.isByteView
                       else scalar s.ty && yes.contains s.name && !no.contains s.name) &&
  p.locals.all (fun s => scalar s.ty && s.placeHome.isNone)

private def destination? : Op → Option Nat
  | .set d _ | .bin _ d .. | .len d _ | .byteLoad d .. | .scalar d _ => some d
  | .move _ d => some d
  | .call _ _ actuals [] => actuals.getLast?
  | _ => none

/-- Payload widths come from the operation producing the word. A comparison
    produces one bit in the data pass and cannot control the geometry pass. -/
private def payloadWidth (ctx : Context) : Op → Nat
  | .byteLoad _ _ _ layout => 8 * layout.bytes
  | .scalar _ (.bits prec _) => prec.width
  | .call name _ _ [] =>
    if (ctx.calls[name]? matches some (.admitted (.expression _ (.compare ..) ..))) then 1 else 0
  | _ => 0

private def safeBin : Bin → Bool
  | .add | .sub | .mul | .band | .bor | .xor | .shl | .shr => true
  | _ => false


inductive Barrier where
  | disabled | frame | unstructured | loopShape | noLoop | orderedMemory
  | replacesInput | sampleGeometry | sampleWidth | layout | unsupportedOperation
  | portableArithmetic | observableOperation
  | scalarBoundary (callee : String)
  | unsupportedExpression (callee : String)
  | callback (callee : String)
  | checkedCall (callee : String)

def Barrier.describe : Barrier → String
  | .disabled => "loop lowering is disabled"
  | .frame => "the worker needs a frame outside scalar and byte-view transport"
  | .unstructured => "control flow cannot be reconstructed without duplicating effects"
  | .loopShape => "the preflight requires one exit and a loop-carried rank at the test"
  | .noLoop => "the worker has no loop"
  | .orderedMemory => "cannot determine the recurrences that require iteration order"
  | .replacesInput => "the worker writes a live input"
  | .sampleGeometry => "the geometry preflight would have to evaluate sample payloads"
  | .sampleWidth => "the preflight cannot prove the sample fits the required representation"
  | .layout => "the byte access requires an unsupported layout"
  | .unsupportedOperation => "the operation has no shape and data projection"
  | .portableArithmetic => "portable arithmetic requires its own rounding boundary"
  | .observableOperation => "the operation has observable effects before preflight completes"
  | .scalarBoundary n => s!"{n} requires a separate scalar arithmetic boundary"
  | .unsupportedExpression n => s!"{n} exceeds the region's arithmetic and operand rules"
  | .callback n => s!"{n} can invoke an opaque callback during the region"
  | .checkedCall n => s!"{n} requires a separate checked call"

structure Rejection where
  reason : Barrier
  pc : Option Nat := none

inductive Assessment where
  | unrequested
  | declined (why : Rejection)
  | candidate (plan : Plan)
  deriving Inhabited

def Assessment.plan? : Assessment → Option Plan
  | .candidate plan => some plan
  | _ => none

def Assessment.report? : Assessment → Option String
  | .unrequested => none
  | .declined why => some why.reason.describe
  | .candidate _ => some "target arithmetic after a shape-only preflight, checked fallback on refusal"

private def Leaf.describe : Leaf → String
  | .expression p _ _ false => s!"{p.spelling} expression permits target contraction within the region"
  | .expression p _ _ true => s!"{p.spelling} expression permits target contraction with ordered recurrences"
  | .fromWord => "exact u32 to f64 conversion"
  | .convert p q => s!"{p.spelling} to {q.spelling} conversion retains its scalar rounding boundary"

def Assessment.sites : Assessment → Array (Nat × String)
  | .unrequested => #[]
  | .declined why => why.pc.toArray.map (·,why.reason.describe)
  | .candidate plan => Id.run do
    let mut sites := #[]
    for h : pc in [:plan.calls.size] do
      if plan.order.headers.contains pc then sites := sites.push (pc,"preserve iteration order of loop-carried arithmetic")
      if let some leaf := plan.calls[pc] then sites := sites.push (pc,leaf.describe)
    return sites

private def check (condition : Bool) (reason : Barrier) (pc : Option Nat := none) : Except Rejection Unit := do
  unless condition do throw ⟨reason,pc⟩

private def admit (p : CheckedProc) (ctx : Context) (effects : EffectPlan)
    (admittedByteLoans : Bool) (trips : Array Loops.Trip) : Except Rejection Plan := do
  check (validFrame p.decl) .frame
  let cursor := effects.atProc p
  let slots := p.decl.slots.toArray
  let argc := p.decl.args.length
  let mut payload := Array.replicate slots.size 0
  for ins in p.code do
    let .step op .. := ins | continue
    if let some d := destination? op then
      payload := payload.modify d (max (payloadWidth ctx op))
  let geometry := fun (a : Arg) => match a with | .reg i => payload[i]! == 0 | .lit _ => true
  let fits := fun (a : Arg) (bits : Nat) => match a with
    | .reg i => decide (payload[i]! ≤ bits)
    | .lit _ => true
  let mut elements := Array.replicate p.code.size none
  let mut scales := Array.replicate p.code.size none
  let mut lengths := Array.replicate argc false
  let mut calls := Array.replicate p.code.size none
  let mut wantsOrder := false
  let mut flow := p.code
  let mut highs : Std.HashSet Nat := {}
  for h : pc in [:p.code.size] do
    let .step op yes _ := p.code[pc] | continue
    if let some d := destination? op then
      check (d ≥ argc || !slots[d]!.live) .replacesInput pc
      if payload[d]! != 0 then
        check (payloadWidth ctx op != 0) .sampleGeometry pc
    let access := match op with
      | .byteLoad _ _ i l | .byteStore _ i _ l => some (i,l)
      | _ => none
    if let some (i,l) := access then
      check (geometry i) .sampleGeometry pc
      check ([1,2,4,8].contains l.bytes) .layout pc
      if let some (elt,scale) := element? p pc i l.bytes then
        elements := elements.set! pc (some elt)
        if let some (atPC,scale) := scale then scales := scales.set! atPC (some scale)
    match op with
    | .cmp _ a b => check (geometry a && geometry b) .sampleGeometry pc
    | .set _ a => check (geometry a) .sampleGeometry pc
    | .bin .mulHi d a (.lit _) =>
      check (geometry a) .sampleGeometry pc
      let .step (.cmp .eq (.reg i) (.lit 0)) next _ := p.code[yes]! | throw ⟨.unsupportedOperation, pc⟩
      check (d == i) .unsupportedOperation pc
      -- checksFor requires a zero high word. Bypass its immediate
      -- test only from this producer, leaving other predecessors alone.
      flow := flow.set! pc (.step op next next)
      if d ≥ argc then highs := highs.insert d
    | .bin b _ a c =>
      check (safeBin b) .unsupportedOperation pc
      check (geometry a && geometry c) .sampleGeometry pc
    | .len _ v => check (v < argc) .frame pc; lengths := lengths.set! v true
    | .byteLoad .. | .clear .. | .drop .. => pure ()
    | .byteStore _ _ value l => check (fits value (l.bytes*8)) .sampleWidth pc
    | .scalar _ (.fromBits prec value) => check (fits value prec.width) .sampleWidth pc
    | .scalar _ (.bits ..) => pure ()
    | .scalar _ (.copy s) | .move s _ =>
      check (!slots[s]!.ty.isByteView && payload[s]! == 0) .sampleGeometry pc
    | .call name _ actuals [] =>
      let leaf ← match ctx.calls[name]? with
        | some (.admitted leaf) => pure leaf
        | some .scalarBoundary => throw ⟨.scalarBoundary name, pc⟩
        | some .unsupportedExpression => throw ⟨.unsupportedExpression name, pc⟩
        | none =>
          if (effects.summary name actuals.length).during.external then throw ⟨.callback name, pc⟩
          else throw ⟨.checkedCall name, pc⟩
      for (i,kind) in leaf.integerOperands actuals do
        match kind with
        | .u32 => check (payload[i]! ≤ 32) .sampleWidth pc
        | .i32 => check (payload[i]! < 32) .sampleWidth pc
        | _ => pure ()
      calls := calls.set! pc (some leaf)
      if leaf matches .expression _ _ _ true then wantsOrder := true
    | .scalar _ instr =>
      if instr.arithmetic then throw ⟨.portableArithmetic, pc⟩
      throw ⟨.unsupportedOperation, pc⟩
    | _ =>
      if (cursor.instruction p.code[pc]!).during.observable then throw ⟨.observableOperation, pc⟩
      throw ⟨.unsupportedOperation, pc⟩
  let mut checks := Array.emptyWithCapacity p.code.size
  for op in p.code, pc in [:p.code.size] do
    checks := checks.push (checksFor payload op scales[pc]! calls[pc]!)
    -- The successful edge preflights this very index, including its scale.
    let .step (.cmp .le a (.lit n)) next _ := op | continue
    if scales[next]!.any (fun s => a == s.index && maxIndex s.width.toUInt64 ≤ n) then
      flow := flow.set! pc (.jump next)
  let succ := edges flow
  let forest := Vive.ControlFlow.LoopForest.discover succ
  check forest.irreducible.isEmpty .unstructured
  check (!forest.loops.isEmpty) .noLoop
  -- The indexed access tests the same product at its low word. Omit
  -- the duplicate check and zero assignment if no active site reads it.
  if !highs.isEmpty then
    for pc in forest.reachable do
      for (_,i) in p.graph.sites[pc]!.homes do highs := highs.erase i
    for pc in forest.reachable do
      let .step (.bin .mulHi d a (.lit width)) next _ := flow[pc]! | continue
      if highs.contains d && scales[next]!.any (fun s => s.index == a && s.width.toUInt64 == width) then
        flow := flow.set! pc (.jump next)
  let mut loops := Array.replicate p.code.size none
  let mut regions := Array.replicate p.code.size none
  for r in forest.loops do
    let parameters := (p.graph.parametersAt r.header).filterMap (·.value.home?)
    let some loop := loopShape? flow r forest.rank parameters slots | throw ⟨.loopShape, r.header⟩
    loops := loops.set! r.header (some loop)
    regions := regions.set! r.header (some r)
  for pc in forest.reachable do
    let some r := (regions[forest.owner[pc]!]?).join | continue
    for target in succ[pc]! do
      unless r.covers forest.rank[target]! do
        let loop := loops[r.header]!.get!
        check (pc == loop.test && target == loop.exit) .loopShape pc
        if let some parent := r.parent then check (regions[parent]!.get!.covers forest.rank[target]!) .loopShape pc
  let joins := postdominators succ forest.reachable
  let byTest := Std.HashMap.ofList (trips.toList.map fun trip => (trip.test,trip))
  let window := fun (loop : Loop) (body : Array Body) => do
    guard (loop.before.isEmpty)
    let trip ← byTest[loop.test]?
    let pcs ← body.mapM fun | .step pc => some pc | _ => none
    Window.ofTrip? p payload slots checks trip loop.rankSlot pcs
  let some (body,seen) := (structureFrom flow loops joins window 0 flow.size).run (Array.replicate flow.size false)
    | throw ⟨.unstructured,none⟩
  check (forest.reachable.all (fun pc => seen[pc]!)) .unstructured
  let marked := fun name => ctx.calls[name]? matches some (.admitted (.expression _ _ _ true))
  let some order := if wantsOrder then Ordered.schedule? p forest marked admittedByteLoans else some {}
    | throw ⟨.orderedMemory,none⟩
  return ⟨body,payload,elements,scales,lengths,calls,order,checks⟩

def assess (p : CheckedProc) (ctx : Option Context) (effects : EffectPlan)
    (enabled frameSupported admittedByteLoans : Bool) (trips : Unit → Array Loops.Trip) : Assessment := Id.run do
  let some context := ctx | return .unrequested
  unless p.code.any (fun
    | .step (.call name ..) .. => context.calls[name]?.any Callee.requestsRegion
    | _ => false) do return .unrequested
  unless enabled do return .declined ⟨.disabled, none⟩
  unless frameSupported do return .declined ⟨.frame, none⟩
  return match admit p context effects admittedByteLoans (trips ()) with
    | .ok plan => .candidate plan
    | .error why => .declined why

end Vive.Core.Optimizer.ArithmeticRegion
