-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Region.Ordered
import Vive.ControlFlow.Loops
import Vive.IEEE

/-! Admission of target-policy arithmetic regions. The original checked worker
    executes whenever a region or a particular sequence of spans is unsuitable. -/
namespace Vive.Core.Native.Region

inductive Leaf where
  | expression (precision : IEEE.Precision) (formula : IEEE.Expression) (kinds : Array IEEE.InputKind) (ordered : Bool)
  | fromWord
  | convert (src dst : IEEE.Precision)
  deriving Inhabited

abbrev Leaves := Std.HashMap String Leaf

def Leaf.integerOperands (leaf : Leaf) (actuals : List Nat) : List (Nat × IEEE.InputKind) :=
  match leaf with
  | .expression _ _ kinds _ => (actuals.zip kinds.toList).filter fun a => !(a.2 matches .fp _)
  | .fromWord => actuals.head?.toList.map fun i => (i, .u32)
  | .convert .. => []

private def arithmetic : IEEE.Expression → Bool
  | .input _ | .bits _ | .convertInput .. => true
  | .neg x | .math1 _ x => arithmetic x
  | .binary _ x y | .math2 _ x y => arithmetic x && arithmetic y
  | .select _ x y yes no => arithmetic x && arithmetic y && arithmetic yes && arithmetic no
  | _ => false

def leaves (procs : List CheckedProc) : Option Leaves := Id.run do
  let mut table : Leaves := {}
  let mut enabled := false
  for p in procs do
    let some (.ambient op) := p.decl.nativeLeaf | continue
    if let some (precision,formula) := op.regionExpression? then
      if arithmetic formula then
        let .ok kinds := op.argumentKinds | continue
        enabled := true
        table := table.insert p.decl.name (.expression precision formula kinds op.orderedRegion)
    else
      match op with
      | .fromU32 .binary64 => table := table.insert p.decl.name .fromWord
      | .convert src dst => table := table.insert p.decl.name (.convert src dst)
      | _ => pure ()
  return if enabled then some table else none

structure Scale where
  index : Arg
  width : Nat
  deriving Inhabited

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
  /-- Locals used only to transport one floating-point precision. -/
  floatWords : Array (Option IEEE.Precision)
  elements : Array (Option Element)
  scales : Array (Option Scale)
  lengths : Array Bool
  order : Ordered.Schedule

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

private def loopShape? (p : CheckedProc) (r : Vive.ControlFlow.NaturalLoop)
    (rank : Array Nat) (phis : List Nat) (slots : Array Slot) : Option Loop := do
  let mut pc := r.header
  let mut before := #[]
  while true do
    let .step op yes no := p.code[pc]! | return ← none
    if let .cmp _ a b := op then
      let positive := r.covers rank[yes]!
      guard (positive != r.covers rank[no]!)
      let mut needed : Std.HashSet Nat := .ofList (inputs a b)
      for prior in before.reverse do
        match p.code[prior]! with
        | .step (.bin _ d x y) .. => if needed.contains d then
            needed := (inputs x y).foldl (·.insert ·) (needed.erase d)
        | .step (.divmod q rem x y) .. => if needed.contains q || needed.contains rem then
            needed := (inputs x y).foldl (·.insert ·) ((needed.erase q).erase rem)
        | .step (.set d (.reg x)) .. => if needed.contains d then needed := (needed.erase d).insert x
        | _ => pure ()
      let rankSlot ← phis.find? fun i => slots[i]!.ty == .word && needed.contains i
      return ⟨r.header,before,pc,positive,if positive then yes else no,if positive then no else yes,rankSlot⟩
    guard (yes > pc && r.covers rank[yes]!)
    guard (op matches .set .. | .bin .. | .divmod .. | .len .. | .clear .. | .drop ..)
    before := before.push pc
    pc := yes
  none

private abbrev Builder := StateT (Array Bool) Option

private def mark (pc : Nat) : Builder Unit := do
  if (← get)[pc]! then failure
  modify (·.set! pc true)

/-- Reconstruct control from checked successors. A shared or unstructured
    block fails admission instead of duplicating its effects. -/
private partial def structureFrom (p : CheckedProc) (loops : Array (Option Loop))
    (joins : Array Nat) (start stop : Nat) : Builder (Array Body) := do
  let mut pc := start
  let mut body := #[]
  while pc != stop && pc != p.code.size do
    if let some loop := loops[pc]! then
      for site in loop.before do mark site
      mark loop.test
      let inside ← structureFrom p loops joins loop.first loop.head
      body := body.push (.loop loop inside)
      pc := loop.exit
    else
      mark pc
      match p.code[pc]! with
      | .jump target => pc := target
      | .step (.cmp ..) yes no =>
        if yes == no then pc := yes
        else
          let join := joins[pc]!
          let left ← structureFrom p loops joins yes join
          let right ← structureFrom p loops joins no join
          body := body.push (.branch pc left right)
          pc := join
      | .step _ yes _ => body := body.push (.step pc); pc := yes
      | .ret _ => body := body.push (.step pc); pc := p.code.size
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

/-- Project a word as a floating carrier only when every producer and
    consumer agrees on its width. Geometry and public word slots keep their ABI. -/
private def floatingCarriers (p : CheckedProc) (payload : Array Nat) (leaves : Leaves) : Array (Option IEEE.Precision) := Id.run do
  let mut uniform := Array.replicate payload.size true
  let mut floating := Array.replicate payload.size false
  for ins in p.code do
    let .step op .. := ins | continue
    if let .call name _ actuals [] := op then
      if let some leaf := leaves[name]? then
        for (i,_) in leaf.integerOperands actuals do uniform := uniform.set! i false
    let role := match op with
      | .byteLoad d _ _ l | .byteStore _ _ (.reg d) l => some (d, 8*l.bytes, false)
      | .scalar d (.bits f _) | .scalar _ (.fromBits f (.reg d)) => some (d, f.width, true)
      | _ => none
    if let some (i, width, fp) := role then
      if payload[i]! != width then uniform := uniform.set! i false
      if fp then floating := floating.set! i true
  let argc := p.decl.args.length
  return payload.mapIdx fun i width =>
    if i < argc || !uniform[i]! || !floating[i]! then none
    else if width == 64 then some .binary64
    else if width == 32 then some .binary32
    else none

private def safeBin : Bin → Bool
  | .add | .sub | .mul | .band | .bor | .xor | .shl | .shr => true
  | _ => false

def plan? (p : CheckedProc) (table : Leaves) : Option Plan := do
  -- Most procedures never request target-specific floating evaluation.
  guard (p.code.any fun
    | .step (.call name ..) .. => (table[name]? matches some (.expression ..))
    | _ => false)
  guard (validFrame p.decl)
  let slots := p.decl.slots.toArray
  let argc := p.decl.args.length
  let mut payload := Array.replicate slots.size 0
  for ins in p.code do
    match ins with
    | .step (.byteLoad d _ _ layout) .. => payload := payload.modify d (max (8*layout.bytes))
    | .step (.scalar d (.bits prec _)) .. => payload := payload.modify d (max prec.width)
    | _ => pure ()
  let geometry := fun (a : Arg) => match a with | .reg i => payload[i]! == 0 | .lit _ => true
  let writable := fun d => d ≥ argc || !slots[d]!.live
  let fits := fun (a : Arg) (bits : Nat) => match a with
    | .reg i => payload[i]! == 0 || payload[i]! ≤ bits
    | .lit _ => true
  let mut elements := Array.replicate p.code.size none
  let mut scales := Array.replicate p.code.size none
  let mut lengths := Array.replicate argc false
  let mut wantsOrder := false
  for h : pc in [:p.code.size] do
    let .step op _ _ := p.code[pc] | continue
    if let some d := destination? op then
      guard (writable d)
      if payload[d]! != 0 then guard (op matches .byteLoad .. | .scalar _ (.bits ..))
    let access := match op with
      | .byteLoad _ _ i l | .byteStore _ i _ l => some (i,l)
      | _ => none
    if let some (i,l) := access then
      guard (geometry i && [1,2,4,8].contains l.bytes)
      if let some (elt,scale) := element? p pc i l.bytes then
        elements := elements.set! pc (some elt)
        if let some (atPC,scale) := scale then scales := scales.set! atPC (some scale)
    match op with
    | .cmp _ a b => guard (geometry a && geometry b)
    | .set _ a => guard (geometry a)
    | .bin b _ a c => guard (safeBin b && geometry a && geometry c)
    | .divmod q rem a b =>
      guard (writable q && writable rem && geometry (.reg q) && geometry (.reg rem) && geometry a && geometry b)
    | .len _ v => guard (v < argc); lengths := lengths.set! v true
    | .byteLoad .. | .clear .. | .drop .. => pure ()
    | .byteStore _ _ value l => guard (fits value (l.bytes*8))
    | .scalar _ (.fromBits prec value) => guard (fits value prec.width)
    | .scalar _ (.bits ..) => pure ()
    | .scalar _ (.copy s) | .move s _ => guard (!slots[s]!.ty.isByteView && payload[s]! == 0)
    | .call name _ actuals [] =>
      let leaf ← table[name]?
      if leaf matches .expression _ _ _ true then wantsOrder := true
      for (i,kind) in leaf.integerOperands actuals do
        match kind with
        | .u32 => guard (fits (.reg i) 32)
        -- Shape preflight never reads payloads. A raw 32-bit sign bit could
        -- require rejection, whereas a byte or 16-bit word is always valid.
        | .i32 => guard (payload[i]! < 32)
        | _ => pure ()
    | _ => none
  let succ := edges p.code
  let forest := Vive.ControlFlow.LoopForest.discover succ
  guard (forest.irreducible.isEmpty && (!forest.loops.isEmpty || p.code.any fun
    | .step (.byteLoad ..) .. | .step (.byteStore ..) .. => true
    | _ => false))
  let mut parameters := Array.replicate p.code.size []
  for param in p.graph.parameters do
    if let .param pc i := param.value then parameters := parameters.modify pc (i :: ·)
  let mut loops := Array.replicate p.code.size none
  for r in forest.loops do
    let loop ← loopShape? p r forest.rank parameters[r.header]! slots
    loops := loops.set! r.header (some loop)
  let mut regions := Array.replicate p.code.size none
  for r in forest.loops do regions := regions.set! r.header (some r)
  for pc in forest.reachable do
    let some r := (regions[forest.owner[pc]!]?).join | continue
    for target in succ[pc]! do
      unless r.covers forest.rank[target]! do
        let loop := loops[r.header]!.get!
        guard (pc == loop.test && target == loop.exit)
        if let some parent := r.parent then guard (regions[parent]!.get!.covers forest.rank[target]!)
  let joins := postdominators succ forest.reachable
  let (body,seen) ← (structureFrom p loops joins 0 p.code.size).run (Array.replicate p.code.size false)
  guard (forest.reachable.all (fun pc => seen[pc]!))
  let order ← if wantsOrder then
    Ordered.schedule? p forest
      (fun name => table[name]? matches some (.expression _ _ _ true))
      (fun name => match table[name]? with
        | some (.expression _ f _ _) => f.inputs
        | some _ => [0]
        | none => [])
  else pure {}
  return ⟨body,payload,floatingCarriers p payload table,elements,scales,lengths,order⟩

end Vive.Core.Native.Region
