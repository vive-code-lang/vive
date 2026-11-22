-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Inputs
import Vive.ControlFlow

namespace Vive.Core

/-- Payload observations name storage slots. Descriptor changes are separate:
    writing a byte cannot change the extent of its view. Masks in a call
    summary name formal positions, and masks at an instruction name actuals. -/
structure Footprint where
  reads : Nat := 0
  writes : Nat := 0
  descriptors : Nat := 0
  allocation : Bool := false
  release : Bool := false
  ownership : Bool := false
  fpEnvironment : Bool := false
  external : Bool := false
  deriving BEq, Inhabited, Repr

def Footprint.join (a b : Footprint) : Footprint :=
  ⟨a.reads ||| b.reads, a.writes ||| b.writes, a.descriptors ||| b.descriptors,
   a.allocation || b.allocation, a.release || b.release, a.ownership || b.ownership,
   a.fpEnvironment || b.fpEnvironment, a.external || b.external⟩

def Footprint.observable (e : Footprint) :=
  e.allocation || e.release || e.ownership || e.fpEnvironment || e.external

def Footprint.stableExtent (e : Footprint) (slot : Nat) : Bool :=
  !e.external && !e.descriptors.testBit slot

private def bit (i : Nat) : Nat := 1 <<< i

/-- A checked helper equivalent to one fallible load. Positions are formals,
    so this fact travels with the worker interface independently of its body. -/
structure ExactRead where
  view : Nat
  result : Nat
  index : Arg
  layout : ByteLayout
  deriving BEq, Repr, Inhabited

private inductive ReadState where
  | before | loaded | refused
  deriving BEq, Inhabited

/-- Copies already share an SSA definition. A join carries the read only when
    every incoming value has that meaning. Resolve demanded block arguments once. -/
private def readResults (p : CheckedProc) (loads : Std.HashSet SSA.Value) (returns : List SSA.Value) : Bool := Id.run do
  if returns.all loads.contains then return true
  let params := Std.HashMap.ofList (p.graph.parameters.toList.map fun phi => (phi.value,phi.inputs))
  let mut known := loads
  let mut active : Std.HashSet SSA.Value := {}
  let mut work := returns.map (·,false)
  while !work.isEmpty do
    let (value,leaving) :: rest := work | break
    work := rest
    if leaving then known := known.insert value; active := active.erase value; continue
    if known.contains value then continue
    let some incoming := params[value]? | return false
    if incoming.isEmpty || active.contains value then return false
    active := active.insert value
    work := incoming.foldl (fun ws v => (v,false) :: ws) ((value,true) :: work)
  return true

/-- A body has the meaning of a single fallible read when every path
    performs that read once and returns its outcome and SSA result intact.
    Local copies and branches can occur on either side of the load. -/
def ExactRead.ofProc? (p : CheckedProc) : Option ExactRead := do
  guard (p.decl.nativeLeaf.isNone && !p.code.isEmpty)
  let args := p.decl.args.toArray
  let [result] := (List.range args.size).filter (fun i => p.decl.isFreshSuccessResult args[i]!) | none
  let [view] := (List.range args.size).filter (fun i => args[i]!.ty == .bytes) | none
  guard (args[result]!.ty == .word && args.toList.zipIdx.all fun (s,i) => i == result ||
    (s.live && p.decl.liveOnExit true s && p.decl.liveOnExit false s && (i == view || s.ty == .word)))
  let localWord := fun i => i ≥ args.size &&
    (p.decl.locals[i-args.size]?).any fun s => s.ty == .word && s.placeHome.isNone
  let mut found : Option ExactRead := none
  let mut loads : Std.HashSet SSA.Value := {}
  let mut returns := []
  let mut seen : Std.HashMap Nat ReadState := {}
  let mut active : Std.HashSet Nat := {}
  let mut work := [(0, ReadState.before, false)]
  while !work.isEmpty do
    let (pc,state,leaving) :: rest := work | break
    work := rest
    if leaving then active := active.erase pc; continue
    guard (!active.contains pc)
    if let some previous := seen[pc]? then
      guard (state == previous)
      continue
    seen := seen.insert pc state
    active := active.insert pc
    work := (pc,state,true) :: work
    let site ← p.graph.sites[pc]?
    match site.instruction with
    | .jump next => work := (next,state,false) :: work
    | .step (.cmp ..) yes no => work := (yes,state,false) :: (no,state,false) :: work
    | .step (.set dst _) next _ =>
      guard (localWord dst.home || (dst.home == result && state == .loaded))
      work := (next,state,false) :: work
    | .step (.byteLoad dst src operand layout) yes no =>
      guard (state == .before && src.home == view && (dst.home == result || localWord dst.home))
      let index ← match operand with
        | .literal n | .use (.literal n) => some (.lit n)
        | .use (.input i) => if (args[i]?).any (fun s => s.ty == .word && s.live) then some (.reg i) else none
        | _ => none
      let read : ExactRead := ⟨view,result,index,layout⟩
      guard (found.all (· == read))
      found := some read
      loads := loads.insert (.result pc dst.home true)
      work := (yes,.loaded,false) :: (no,.refused,false) :: work
    | .ret true =>
      guard (state == .loaded)
      let returned ← site.returns.find? (·.home == result)
      returns := returned.value :: returns
    | .ret false => guard (state == .refused)
    | _ => none
  guard (readResults p loads returns)
  found

def ExactRead.apply (r : ExactRead) (args : List Nat) : Option Op := do
  let index ← match r.index with
    | .lit n => some (.lit n)
    | .reg i => (fun j => .reg j) <$> args[i]?
  return .byteLoad (← args[r.result]?) (← args[r.view]?) index r.layout

/-- The effects accumulated up to an ordinary return include earlier writes
    even if the final operation refuses. Effects on a faulting or divergent
    prefix also appear in `during`. -/
structure CallSummary where
  success : Option Footprint := none
  refusal : Option Footprint := none
  during : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  exactRead : Option ExactRead := none
  deriving Inhabited, Repr, BEq

def CallSummary.readOnly (s : CallSummary) : Bool :=
  !s.during.observable && s.during.writes == 0 && s.during.descriptors == 0

def CallSummary.pure (s : CallSummary) : Bool := s.readOnly && s.during.reads == 0

def CallSummary.total (s : CallSummary) : Bool :=
  s.success.isSome && s.refusal.isNone && !s.mayFault && !s.mayDiverge

def CallSummary.unknown (arity : Nat) : CallSummary :=
  let all := bit arity - 1
  let e : Footprint := ⟨all,all,all,true,true,true,true,true⟩
  ⟨some e, some e, e, true, true, none⟩

/-- Updates to existing payload cells leave the receiver descriptor intact.
    Other operands of an exchange, for example, can receive new descriptors. -/
def Op.writesPayloadOnly (op : Op) (i : Nat) : Bool := match op with
  | .object (.write s ..) | .store s .. | .byteStore s .. | .exchange s .. | .swap s .. | .copyWithin s ..
  | .reverseRange s .. | .copyFromSlice s .. | .smoveWithin s .. | .srotate s ..
  | .bank (.copy s ..) => i == s
  | _ => false

/-- Facts supplied by the compilation unit about linked workers and host
    projections. A representation-independent summary assumes a projection
    can run provider code. Native compilation supplies its actual accessor ABI. -/
structure EffectContext where
  lookup : String → Nat → CallSummary := fun _ => CallSummary.unknown
  isCallback : Array Slot → HostView.Op → Bool → Bool := fun _ _ _ => true

private def primitive (ctx : EffectContext) (slots : Array Slot) (op : Op) (ok : Bool) : Footprint := Id.run do
  let mut e : Footprint := match op with
    | .alloc .. | .fromWords .. | .init .. | .sinit .. | .reserve .. => { allocation := true }
    | .shrinkTo .. => { allocation := true, release := ok }
    | .releaseEmpty .. => { release := ok }
    | .drop i => { release := ok && slots[i]!.ty.owns }
    | .scalar _ s => { fpEnvironment := s.arithmetic }
    | .host h => {external := ctx.isCallback slots h ok}
    | .protocol .. | .bank .. | .choice | .joinStart
    | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => { external := true }
    | _ => {}
  e := op.foldOperands e (fun state role i => Id.run do
    let t := slots[i]!.ty
    if t.isScalar then return state
    let m := bit i
    let mut f := state
    -- Borrowed reads and updates can inspect payload. Treat descriptor-only
    -- reads conservatively here; scalar expressions remain completely pure.
    if role matches .read | .update | .address | .take then f := {f with reads := f.reads ||| m}
    if ok then
      if role == .update then f := {f with writes := f.writes ||| m}
      if (role matches .write | .take | .clear) || (role == .update && !op.writesPayloadOnly i) then
        f := {f with descriptors := f.descriptors ||| m}
      if t.owns && ((role matches .take | .clear | .write) ||
          (role == .update && !op.writesPayloadOnly i)) then f := {f with ownership := true}
    return f) fun state _ => state
  return e

/-- Coordinates of an effect at a checked instruction. The table of slots
    and the call contracts belong to the caller, including for imported code. -/
structure EffectCursor where
  private ctx : EffectContext
  private inputs : InputPlan
  private slots : Array Slot
  private calls : SSA.Signatures

/-- Map formals to the storage at this call. Changing the occupancy of a
    place changes its descriptor even without a payload write. A window
    formal cannot replace its caller's descriptor. -/
private def EffectCursor.instantiate (c : EffectCursor) (name : String) (args : List Nat)
    (ws : List CallWindow) (exit : Option SSA.Exit) (e : Footprint) : Footprint := Id.run do
  let retained := c.inputs.getD name []
  let formals := c.calls.get! name
  let mut r := {e with reads := 0, writes := 0, descriptors := 0}
  for (a,j) in args.zipIdx do
    let m := bit a
    if e.reads.testBit j then r := {r with reads := r.reads ||| m}
    if e.writes.testBit j then r := {r with writes := r.writes ||| m}
    let changes := e.descriptors.testBit j || (!c.slots[a]!.ty.isScalar &&
      exit.any fun side => formals[j]!.input != formals[j]!.occupied side)
    if changes && !retained.contains j && !ws.any (·.position == j) then
      r := {r with descriptors := r.descriptors ||| m}
  return r

private def EffectCursor.onOp? (c : EffectCursor) (op : Op) (exit : SSA.Exit) : Option Footprint :=
  match exit, op with
  | .preflight, .call _ _ _ (_ :: _) => some {}
  | .preflight, _ => none
  | _, .call name _ args ws =>
    let callee := c.ctx.lookup name args.length
    (if exit == .success then callee.success else callee.refusal).map
      (c.instantiate name args ws (some exit))
  | .refusal, _ => if op.canTakeFailure then some (primitive c.ctx c.slots op false) else none
  | .success, _ => some (primitive c.ctx c.slots op true)

def EffectCursor.onOp (c : EffectCursor) (op : Op) (exit : SSA.Exit) : Footprint :=
  (c.onOp? op exit).getD {}

/-- The prefix may include effects on a call path that never returns. The
    successors describe only effects committed on each particular return. -/
structure EffectTransfer where
  next : List (Nat × Footprint) := []
  during : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  deriving Inhabited

def EffectCursor.instruction (c : EffectCursor) : Instr → EffectTransfer
  | .jump dst => {next := [(dst,{})]}
  | .ret _ => {}
  | .fault => {mayFault := true, during := {release := true}}
  | .step op yes no => Id.run do
    let mut next := []
    if let some e := c.onOp? op .success then next := (yes,e) :: next
    if let some e := c.onOp? op .refusal then next := (no,e) :: next
    if let some e := c.onOp? op .preflight then next := (no,e) :: next
    let returns := next.foldl (fun seen edge => seen.join edge.2) ({} : Footprint)
    if let .call name _ args ws := op then
      let s := c.ctx.lookup name args.length
      let during := returns.join (c.instantiate name args ws none s.during)
      return ⟨next,during,s.mayFault,s.mayDiverge⟩
    return {next, during := returns, mayFault := returns.external, mayDiverge := returns.external}

/-- Conservative backing origins through moves, projections, aggregation and
    calls. A join retains every possible input allocation; local slot numbers
    are never treated as allocation identities. -/
private def inputRoots (p : CheckedProc) (slots : Array Slot) : Array Nat := Id.run do
  let mut roots := slots.mapIdx fun i s =>
    if i < p.decl.args.length && !s.ty.isScalar && s.live then bit i else
      match s.byteSource with | some (.input j) => bit j | _ => 0
  let mut successors : Array (List Nat) := Array.replicate slots.size []
  for ins in p.code do
    let .step op .. := ins | continue
    let (sources,targets) := op.foldOperands (([],[]) : List Nat × List Nat) (fun (src,dst) role i =>
      if slots[i]!.ty.isScalar then (src,dst) else
        (if role matches .read | .take | .update | .address | .actual then i :: src else src,
         if role matches .write | .update | .actual then i :: dst else dst)) fun acc _ => acc
    for i in sources do
      for j in targets do
        if i != j then successors := successors.modify i (j :: ·)
  let mut work := (List.range slots.size).filter fun i => roots[i]! != 0
  while true do
    let i :: rest := work | break
    work := rest
    for j in successors[i]! do
      let joined := roots[j]! ||| roots[i]!
      if joined != roots[j]! then
        roots := roots.set! j joined
        work := j :: work
  return roots

private def exportFootprint (e : Footprint) (roots : Array Nat) (arity : Nat) : Footprint := Id.run do
  let mut r := {e with reads := 0, writes := 0, descriptors := e.descriptors &&& (bit arity - 1)}
  for h : i in [:roots.size] do
    if e.reads.testBit i then r := {r with reads := r.reads ||| roots[i]}
    if e.writes.testBit i then r := {r with writes := r.writes ||| roots[i]}
  return r

/-- A syntactic cycle can diverge. DFS colors avoid classifying a backwards
    edge in an acyclic source layout as divergence. -/
private def reachable (rows : Array EffectTransfer) : Array Nat × Bool := Id.run do
  let mut colors := Array.replicate rows.size (0 : Nat)
  let mut live := #[]
  let mut cycle := false
  let mut stack := [(0,false)]
  while true do
    let (i,leaving) :: rest := stack | break
    stack := rest
    if leaving then colors := colors.set! i 2
    else if colors[i]! == 1 then cycle := true
    else if colors[i]! == 0 then
      live := live.push i
      colors := colors.set! i 1
      stack := rows[i]!.next.foldl (fun s (j,_) => (j,false) :: s) ((i,true) :: stack)
  return (live,cycle)

/-- A reachable edge contributes to a return if its destination can reach
    that return. Propagating two exit bits visits a block at most twice and
    avoids repeatedly propagating growing memory footprints around a cycle. -/
private def returning (p : CheckedProc) (rows : Array EffectTransfer) (live : Array Nat) : Array Nat := Id.run do
  let mut preds : Array (List Nat) := Array.replicate rows.size []
  let mut ends := Array.replicate rows.size 0
  let mut work := []
  for pc in live do
    for (dst,_) in rows[pc]!.next do preds := preds.modify dst (pc :: ·)
    if let .ret ok := p.code[pc]! then
      ends := ends.set! pc (if ok then 1 else 2)
      work := pc :: work
  while true do
    let pc :: rest := work | break
    work := rest
    for src in preds[pc]! do
      let joined := ends[src]! ||| ends[pc]!
      if joined != ends[src]! then
        ends := ends.set! src joined
        work := src :: work
  return ends

/-- Ambient leaves have a checked scalar signature. Evaluation can observe
    rounding, set flags or math-library errno, and trap. Integer range checks
    refuse before evaluation, without touching those effects or any view. -/
private def ambientSummary (op : AmbientOp) : CallSummary :=
  let fallible := match op with
    | .truncI32 _ | .truncI64 _ | .truncU32 _ | .truncU64 _ => true
    | _ => op.argumentKinds.toOption.get!.any fun k => k matches .i32 | .u32
  let fp : Footprint := {fpEnvironment := true}
  {success := some fp, refusal := if fallible then some {} else none, during := fp, mayFault := true}

private def summarize (p : CheckedProc) (inputs : InputPlan) (read : String → Option ExactRead) (ctx : EffectContext) : CallSummary := Id.run do
  if let some (.ambient op) := p.decl.nativeLeaf then return ambientSummary op
  if p.decl.nativeLeaf.isSome || p.code.isEmpty then return CallSummary.unknown p.decl.args.length
  let slots := p.decl.slots.toArray
  let cursor : EffectCursor := ⟨ctx,inputs,slots,p.graph.calls⟩
  let rows := p.code.map cursor.instruction
  let (live,cycle) := reachable rows
  let ends := returning p rows live
  let mut yes : Footprint := {}
  let mut no : Footprint := {}
  let mut result : CallSummary := {mayDiverge := cycle}
  for pc in live do
    let row := rows[pc]!
    result := {result with
      during := result.during.join row.during
      mayFault := result.mayFault || row.mayFault
      mayDiverge := result.mayDiverge || row.mayDiverge}
    for (dst,e) in row.next do
      if ends[dst]!.testBit 0 then yes := yes.join e
      if ends[dst]!.testBit 1 then no := no.join e
  let roots := if result.during.reads == 0 && result.during.writes == 0 then #[] else inputRoots p slots
  let formal := (exportFootprint · roots p.decl.args.length)
  return {result with
    success := if ends[0]!.testBit 0 then some (formal yes) else none
    refusal := if ends[0]!.testBit 1 then some (formal no) else none
    during := formal result.during, exactRead := read p.decl.name}

private abbrev Summaries := Std.HashMap String (Thunk CallSummary)

/-- Returning paths and effects grow monotonically from the empty set. An
    intra-component call may diverge even before a returning path is known. -/
private def recursiveSummaries (members : List CheckedProc) (inputs : InputPlan)
    (read : String → Option ExactRead) (outside : EffectContext) : Std.HashMap String CallSummary := Id.run do
  let mut rows := Std.HashMap.ofList (members.map fun p => (p.decl.name, {mayDiverge := true : CallSummary}))
  let bodies := members.toArray
  let mut callers : Std.HashMap String (List Nat) := {}
  for (p,i) in members.zipIdx do
    for (callee,_) in (p.graph.flow.get.toOption.map (·.calls)).getD [] do
      if rows.contains callee then callers := callers.alter callee fun uses => some (i :: uses.getD [])
  let mut pending := List.range bodies.size
  let mut queued := Array.replicate bodies.size true
  while true do
    let i :: rest := pending | break
    pending := rest
    queued := queued.set! i false
    let p := bodies[i]!
    let s := summarize p inputs read {outside with lookup := fun n k => (rows[n]?).getD (outside.lookup n k)}
    let s := {s with mayDiverge := true}
    if rows[p.decl.name]! != s then
      rows := rows.insert p.decl.name s
      for caller in callers.getD p.decl.name [] do
        unless queued[caller]! do
          queued := queued.set! caller true
          pending := caller :: pending
  return rows

private def indexSummaries (graph : Checked) (inputs : InputPlan) (base : EffectContext) (read : String → Option ExactRead) : Summaries := Id.run do
  let procs := graph.procs.toArray
  let ids := Std.HashMap.ofList (graph.procs.map (·.decl.name)).zipIdx
  let calls := procs.map fun p =>
    (p.graph.flow.get.toOption).elim [] fun flow => flow.calls.filterMap (fun (n,_) => ids[n]?)
  let mut known : Summaries := {}
  for component in (Vive.ControlFlow.components? calls).get! do
    let before := known
    let ctx := {base with lookup := fun n k => (before[n]?).elim (base.lookup n k) (·.get)}
    if let [i] := component then
      let p := procs[i]!
      let name := p.decl.name
      if p.decl.nativeLeaf matches some (.linked _) then
        known := known.insert name (Thunk.mk fun _ => base.lookup name p.decl.args.length)
        continue
      unless calls[i]!.contains i do
        known := known.insert name (Thunk.mk fun _ => summarize p inputs read ctx)
        continue
    let members := component.map (procs[·]!)
    let fixed := Thunk.mk fun _ => recursiveSummaries members inputs read ctx
    for p in members do
      let name := p.decl.name
      known := known.insert name (Thunk.mk fun _ => fixed.get[name]!)
  return known

structure EffectPlan where
  private procedures : Thunk (Std.HashMap String CheckedProc)
  private reads : Thunk (Std.HashMap String (Thunk (Option ExactRead)))
  private summaries : Thunk Summaries
  private inputs : InputPlan
  private ctx : EffectContext

def EffectPlan.build (graph : Checked) (inputs : InputPlan)
    (ctx : EffectContext := {}) : EffectPlan :=
  let reads := Thunk.mk fun _ => Std.HashMap.ofList (graph.procs.map fun p =>
    (p.decl.name,Thunk.mk fun _ => if p.decl.nativeLeaf matches some (.linked _) then
      (ctx.lookup p.decl.name p.decl.args.length).exactRead else ExactRead.ofProc? p))
  let lookup := fun name => (reads.get[name]?).bind (·.get)
  ⟨Thunk.mk (fun _ => graph.proceduresByName),reads,Thunk.mk (fun _ => indexSummaries graph inputs ctx lookup),inputs,ctx⟩

def EffectPlan.procedure? (plan : EffectPlan) (name : String) := plan.procedures.get[name]?

/-- Local and published reads carry the same result and ordinary-exit contract. -/
def EffectPlan.exactRead? (plan : EffectPlan) (name : String) : Option ExactRead :=
  (plan.reads.get[name]?).bind (·.get)

def EffectPlan.writtenActuals (plan : EffectPlan) (name : String) (args : List Nat) :=
  plan.inputs.writes name args

def EffectPlan.summary (plan : EffectPlan) (name : String) (arity := 0) : CallSummary :=
  (plan.summaries.get[name]?).elim (plan.ctx.lookup name arity) (·.get)

def EffectPlan.atProc (plan : EffectPlan) (p : CheckedProc) : EffectCursor :=
  ⟨{plan.ctx with lookup := fun n k => plan.summary n k}, plan.inputs, p.decl.slots.toArray, p.graph.calls⟩

def EffectCursor.onEdge (c : EffectCursor) (ins : Instr) (exit : SSA.Exit) : Footprint :=
  match ins with
  | .step op .. => c.onOp op exit
  | .fault => {release := true}
  | _ => {}

def EffectPlan.onEdge (plan : EffectPlan) (p : CheckedProc) (pc : Nat) (exit : SSA.Exit) : Footprint :=
  (p.code[pc]?).elim {} fun ins => (plan.atProc p).onEdge ins exit

/-- All observable effects, including those committed before a fault or
    divergence. A schedule which changes order must account for those too. -/
def EffectPlan.region (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) : Footprint :=
  let cursor := plan.atProc p
  pcs.foldl (init := ({} : Footprint)) fun row pc =>
    row.join (cursor.instruction p.code[pc]!).during

def EffectPlan.stableExtent (plan : EffectPlan) (p : CheckedProc) (pcs : Array Nat) (slot : Nat) : Bool :=
  (plan.region p pcs).stableExtent slot

end Vive.Core
