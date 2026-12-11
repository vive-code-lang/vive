-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.AmbientSignature
import Vive.Core.Check.PlaceState
import Vive.Core.ScalarInputs
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.ExactAccess
import Vive.Core.Optimize.LoanSplit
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

private def Footprint.affectsEnvironment (e : Footprint) :=
  e.allocation || e.release || e.fpEnvironment || e.external

def Footprint.observable (e : Footprint) :=
  e.ownership || e.affectsEnvironment

def Footprint.stableExtent (e : Footprint) (slot : Nat) : Bool :=
  !e.external && !e.descriptors.testBit slot

private def bit (i : Nat) : Nat := 1 <<< i

/-- Comparing two entry words can lead directly to an effect-free success.
    This is a conditional call fact, independent of the worker's other paths. -/
structure EarlySuccess where
  op : IR.Cmp
  left : Arg
  right : Arg
  whenTrue : Bool
  deriving Inhabited, Repr, BEq

private def entryWord (arity : Nat) : Arg → Bool
  | .lit _ => true
  | .reg i => i < arity

/-- The frontend may initialize scratch words before the first branch.
    Ignore those writes only if the branch reads literals or original inputs. -/
def EarlySuccess.find? (code : Array Instr) (arity pc : Nat) : Option EarlySuccess :=
  if h : pc < code.size then
    match code[pc] with
    | .step (.set i _) next _ =>
      if i >= arity && next == pc + 1 then EarlySuccess.find? code arity (pc + 1) else none
    | .step (.cmp op x y) yes no =>
      let hit := code[yes]? matches some (.ret true)
      if entryWord arity x && entryWord arity y && (hit || (code[no]? matches some (.ret true))) then
        some ⟨op,x,y,hit⟩ else none
    | _ => none
  else none
termination_by code.size - pc

def EarlySuccess.ofProc? (p : CheckedProc) : Option EarlySuccess := do
  guard (p.decl.nativeLeaf.isNone && p.decl.args.all fun s =>
    s.live && s.ty == .word && s.methodMode == .input)
  EarlySuccess.find? p.code p.decl.args.length 0

/-- The effects accumulated up to an ordinary return include earlier writes
    even if the final operation refuses. Effects on a faulting or divergent
    prefix also appear in `during`. -/
structure CallSummary where
  success : Option Footprint := none
  refusal : Option Footprint := none
  during : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  earlySuccess? : Option EarlySuccess := none
  exactAccess : Option ExactAccess := none
  indices : Option ReturnBounds.Summary := none
  split? : Option LoanSplit := none
  /-- Formal inputs used by a reachable indexed read of inline array storage. -/
  indexedReads? : Option Nat := none
  deriving Inhabited, Repr, BEq

/-- When every formal is a scalar or a shared reference input, no owner
    crosses the call boundary. An ownership transfer alone describes a
    private value in the callee. Payload writes still affect the caller. -/
def CallSummary.readOnlyForShared (s : CallSummary) : Bool :=
  !s.during.affectsEnvironment && s.during.writes == 0 && s.during.descriptors == 0

def CallSummary.readOnly (s : CallSummary) : Bool :=
  !s.during.ownership && s.readOnlyForShared

def CallSummary.pure (s : CallSummary) : Bool := s.readOnly && s.during.reads == 0

def CallSummary.total (s : CallSummary) : Bool :=
  s.success.isSome && s.refusal.isNone && !s.mayFault && !s.mayDiverge

def CallSummary.unknown (arity : Nat) : CallSummary :=
  let all := bit arity - 1
  let e : Footprint := ⟨all,all,all,true,true,true,true,true⟩
  {success := some e, refusal := some e, during := e, mayFault := true, mayDiverge := true}

/-- Remove descriptor changes for places whose value is preserved. Writes
    through handles and all other effects of a provider remain observable. -/
private def CallSummary.preserving (s : CallSummary) (mask : Nat) : CallSummary :=
  if mask == 0 then s else
    let keep := fun (e : Footprint) => {e with descriptors := e.descriptors ^^^ (e.descriptors &&& mask)}
    {s with success := s.success.map keep, refusal := s.refusal.map keep, during := keep s.during}

private def providerSummary (d : Proc) : CallSummary :=
  -- The leading callback context or indirect receiver is passed as state.
  let first := if d.callback.isSome || (d.nativeLeaf matches some (.indirect _)) then 1 else 0
  let preserved := ((d.args.drop first).zipIdx first).foldl (fun mask (s,i) =>
    if s.live && (s.ty matches .named .. | .array ..) && !Foreign.editsInput d s &&
        d.liveOnExit true s && d.liveOnExit false s then mask ||| bit i else mask) 0
  (CallSummary.unknown d.args.length).preserving preserved

/-- Updates to existing payload cells leave the receiver descriptor intact.
    Other operands of an exchange, for example, can receive new descriptors. -/
def Op.writesPayloadOnly (op : Op) (i : Nat) : Bool := match op with
  | .object (.write s ..) | .store s .. | .byteStore s .. | .exchange s .. | .exchangeField s .. | .swap s .. | .copyWithin s ..
  | .reverseRange s .. | .copyFromSlice s .. | .smoveWithin s .. | .srotate s ..
  | .bank (.copy s ..) => i == s
  | _ => false

/-- Facts supplied by the compilation unit about linked workers and host
    projections. A representation-independent summary assumes a projection
    can run provider code. Native compilation supplies its actual accessor ABI. -/
structure EffectContext where
  admittedFields : Bool := false
  lookup : String → Nat → CallSummary := fun _ => CallSummary.unknown
  isCallback : Array Slot → HostView.Op → Bool → Bool := fun _ _ _ => true
  /-- Extent of a provider's precomputed rows in this compilation unit. -/
  imageCount? : String → Option Nat := fun _ => none

private def primitive (ctx : EffectContext) (slots : Array Slot) (op : Op) (ok : Bool) : Footprint := Id.run do
  let mut e : Footprint := match op with
    | .destination (.claim _ a _) | .destination (.cancel a _) | .destination (.fill a ..) =>
      { writes := if ok then bit a else 0 }
    | .destination (.prepare ..) | .alloc .. | .fromWords .. | .cellNew .. | .init .. | .sinit .. | .reserve .. => { allocation := true }
    | .shrinkTo .. => { allocation := true, release := ok }
    | .cellTake .. | .releaseEmpty .. => { release := ok }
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

/-- Trace a payload back through moves, projections and calls. A transfer
    with several sources and destinations shares one list of sources. -/
private def payloadSources (p : CheckedProc) (slots : Array Slot) (inputs : InputPlan) : Array (List Nat) := Id.run do
  let mut edges := Array.replicate slots.size []
  for ins in p.code do
    let .step op .. := ins | continue
    let (sources,targets) := op.foldOperands (([],[]) : List Nat × List Nat) (fun (src,dst) role i =>
      if slots[i]!.ty.isScalar then (src,dst) else
        (if role matches .read | .take | .update | .address | .actual then i :: src else src,
         if role matches .write | .update | .actual then i :: dst else dst)) fun acc _ => acc
    -- Passing a descriptor by value or lending a window cannot replace
    -- its backing. Payload writes belong to that actual alone.
    let targets := match op with
      | .call name _ args windows =>
        let retained := inputs.getD name []
        args.zipIdx.filterMap fun (actual : Nat × Nat) =>
          let (j,pos) := actual
          if slots[j]!.ty.isScalar || (slots[j]!.ty.isByteView &&
              (retained.contains pos || windows.any (·.position == pos))) then none else some j
      | _ => targets
    if sources.isEmpty || targets.isEmpty then continue
    let mut from_ := sources
    if (sources matches _ :: _ :: _) && (targets matches _ :: _ :: _) then
      from_ := [edges.size]
      edges := edges.push sources
    for j in targets do
      for i in from_ do
        if i != j then edges := edges.modify j (i :: ·)
  return edges

/-- A summary needs the input origins of each observed set, never a set
    of all possible origins for every slot. Visit each edge at most once
    per observation, including cycles shared by multiple call arguments. -/
private def payloadInputs (edges : Array (List Nat)) (slots : Array Slot) (arity seen : Nat) : Nat := Id.run do
  if seen == 0 then return 0
  let mut marked := Array.replicate edges.size false
  let mut work := []
  for i in [:slots.size] do
    if seen.testBit i then
      marked := marked.set! i true
      work := i :: work
  let mut roots := 0
  while true do
    let i :: rest := work | break
    work := rest
    if let some s := slots[i]? then
      if i < arity && !s.ty.isScalar && s.live then roots := roots ||| bit i
      else if let some (.input j) := s.byteSource then roots := roots ||| bit j
    for j in edges[i]! do
      unless marked[j]! do
        marked := marked.set! j true
        work := j :: work
  return roots

private def exportFootprint (backing : Nat → Nat) (arity : Nat) (e : Footprint) : Footprint :=
  {e with reads := backing e.reads, writes := backing e.writes, descriptors := e.descriptors &&& (bit arity - 1)}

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

/-- Opening a product and rejoining its fields in place need not change
    the caller's value. Look through those transfers to each field's home. -/
private def unchangedPartitions (c : EffectCursor) (p : CheckedProc) (live : Array Nat)
    (rows : Array EffectTransfer) (keptScalar : String → Nat → Bool) (candidates : Nat) : Nat := Id.run do
  unless candidates != 0 && c.slots.any (fun s => s.placeHome.any fun h => candidates.testBit h.1) do return 0
  -- Parents precede children. Only the root matters here, even for deep paths.
  let mut roots := Array.emptyWithCapacity c.slots.size
  for s in c.slots do
    let i := match s.placeHome with | some (parent,_) => roots[parent]! | none => roots.size
    roots := roots.push i
  let root := fun i : Nat => roots[i]!
  let mut opened := 0
  let mut changed := 0
  for pc in live do
    let .step op .. := p.code[pc]! | continue
    match op with
    | .pack dst fs | .unpack dst fs =>
      if Check.partition (c.slots[·]!) dst fs then
        let i := root dst
        let s := c.slots[i]!
        if candidates.testBit i && s.live && p.decl.liveOnExit true s && p.decl.liveOnExit false s then
          opened := opened ||| bit i
        continue
    | .call name _ args _ =>
      for (i,j) in args.zipIdx do
        unless candidates.testBit (root i) do continue
        let writes := if c.slots[i]!.ty.isScalar then
          root i != i && !(c.inputs.getD name []).contains j && !keptScalar name j
          else rows[pc]!.during.descriptors.testBit i
        if writes then
          changed := changed ||| bit (root i)
      continue
    | _ => pure ()
    changed := op.foldOperands changed (fun m role i =>
      if (role matches .write | .update | .take | .clear) && candidates.testBit (root i)
        then m ||| bit (root i) else m) fun m _ => m
  return opened ^^^ (opened &&& changed)

private def summarize (keptScalar : String → Nat → Bool) (p : CheckedProc) (inputs : InputPlan) (access : String → Option ExactAccess) (ctx : EffectContext) : CallSummary := Id.run do
  if let some (.ambient op) := p.decl.nativeLeaf then return ambientSummary op
  if p.decl.nativeLeaf matches some (.external _) | some (.indirect _) then return providerSummary p.decl
  if p.decl.nativeLeaf.isSome || p.code.isEmpty then return CallSummary.unknown p.decl.args.length
  let slots := p.decl.slots.toArray
  let cursor : EffectCursor := ⟨ctx,inputs,slots,p.graph.calls⟩
  let rows := p.code.map cursor.instruction
  let (live,cycle) := reachable rows
  let ends := returning p rows live
  let mut yes : Footprint := {}
  let mut no : Footprint := {}
  let mut indexedSlots := 0
  let mut result : CallSummary := {mayDiverge := cycle}
  let arrays := p.decl.args.zipIdx.foldl (fun m (s,i) =>
    if s.live && (s.ty matches .array ..) then m ||| bit i else m) 0
  for pc in live do
    let row := rows[pc]!
    match p.code[pc]! with
    | .step (.borrowCell _ src (.reg _)) ..
    | .step (.object (.read _ src (.reg _) _)) ..
    | .step (.load _ src (.reg _)) .. =>
      if slots[src]!.ty.referent matches .array .. then indexedSlots := indexedSlots ||| bit src
    | .step (.call name _ args _) .. =>
      if let some mask := (ctx.lookup name args.length).indexedReads? then
        for (arg, i) in args.zipIdx do
          if mask.testBit i then indexedSlots := indexedSlots ||| bit arg
    | _ => pure ()
    -- Direct array writes replace inline values without changing the array's
    -- extent. Calls already distinguish these from writes to detached copies.
    let during := if arrays == 0 || (p.code[pc]! matches .step (.call ..) ..) then row.during
      else
        -- Read the mask before the record update. Lean 4.19 can otherwise
        -- release a boxed Nat while the updated footprint still refers to it.
        let changed := arrays &&& row.during.writes
        {row.during with descriptors := row.during.descriptors ||| changed}
    result := {result with
      during := result.during.join during
      mayFault := result.mayFault || row.mayFault
      mayDiverge := result.mayDiverge || row.mayDiverge}
    for (dst,e) in row.next do
      if ends[dst]!.testBit 0 then yes := yes.join e
      if ends[dst]!.testBit 1 then no := no.join e
  let arity := p.decl.args.length
  let edges := if result.during.reads == 0 && result.during.writes == 0 then #[] else payloadSources p slots inputs
  let backing := payloadInputs edges slots arity
  let indexed := backing indexedSlots
  let formal := exportFootprint backing arity
  let contract := {result with
    earlySuccess? := EarlySuccess.ofProc? p
    indexedReads? := if indexed == 0 then none else some indexed
    success := if ends[0]!.testBit 0 then some (formal yes) else none
    refusal := if ends[0]!.testBit 1 then some (formal no) else none
    during := formal result.during, exactAccess := access p.decl.name}
  return contract.preserving (unchangedPartitions cursor p live rows keptScalar contract.during.descriptors)

-- Delayed workers retain earlier components. Share unchanged subtrees
-- between those snapshots when a new component enters the index.
private abbrev Accesses := Std.TreeMap String (Thunk (Option ExactAccess))
private abbrev Summaries := Std.TreeMap String (Thunk CallSummary)

/-- Returning paths and effects grow monotonically from the empty set. An
    intra-component call may diverge even before a returning path is known. -/
private def recursiveSummaries (keptScalar : String → Nat → Bool) (members : List CheckedProc) (inputs : InputPlan)
    (access : String → Option ExactAccess) (outside : EffectContext) : Std.HashMap String CallSummary := Id.run do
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
    let s := summarize keptScalar p inputs access {outside with lookup := fun n k => (rows[n]?).getD (outside.lookup n k)}
    let s := {s with mayDiverge := true}
    if rows[p.decl.name]! != s then
      rows := rows.insert p.decl.name s
      for caller in callers.getD p.decl.name [] do
        unless queued[caller]! do
          queued := queued.set! caller true
          pending := caller :: pending
  return rows

private structure Component where
  members : List CheckedProc
  recursive : Bool

private def components (graph : Checked) : List Component :=
  let procs := graph.procs.toArray
  let ids := Std.HashMap.ofList (graph.procs.map (·.decl.name)).zipIdx
  let calls := procs.map fun p =>
    (p.graph.flow.get.toOption).elim [] fun flow => flow.calls.filterMap (fun (n,_) => ids[n]?)
  (Vive.ControlFlow.components? calls).get!.map fun members =>
    ⟨members.filterMap (procs[·]?), members.length > 1 || members.any fun i => calls[i]!.contains i⟩

-- Capture the access table's thunk here. A lookup defined beside its
-- constructor can inline the table construction into each name lookup.
private def indexSummaries (keptScalar : String → Nat → Bool) (order : List Component) (inputs : InputPlan)
    (base : EffectContext) (accesses : Thunk Accesses) (lookup : String → Option CheckedProc) : Summaries := Id.run do
  let access := fun name => (accesses.get[name]?).bind (·.get)
  let mut known : Summaries := {}
  for component in order do
    let before := known
    let ctx := {base with lookup := fun n k => (before[n]?).elim (base.lookup n k) (·.get)}
    if let [p] := component.members then
      let name := p.decl.name
      if p.decl.nativeLeaf matches some (.linked _) then
        known := known.insert name (Thunk.mk fun _ => base.lookup name p.decl.args.length)
        continue
      unless component.recursive do
        known := known.insert name (Thunk.mk fun _ =>
          let summary := summarize keptScalar p inputs access ctx
          if summary.success.any (fun e => !e.external && e.descriptors != 0) then
            {summary with split? := LoanSplit.infer lookup p}
          else summary)
        continue
    let members := component.members
    let fixed := Thunk.mk fun _ => recursiveSummaries keptScalar members inputs access ctx
    for p in members do
      let name := p.decl.name
      known := known.insert name (Thunk.mk fun _ => fixed.get[name]!)
  return known

/-- Summarize transparent forwarding chains without opening imported bodies.
    A recursive edge has no exact single-access guarantee. -/
private def indexAccesses (order : List Component) (ctx : EffectContext) : Accesses := Id.run do
  let mut found : Accesses := {}
  for component in order do
    let before := found
    for p in component.members do
      let name := p.decl.name
      let query := Thunk.mk fun _ => if p.decl.nativeLeaf matches some (.linked _) then
        (ctx.lookup name p.decl.args.length).exactAccess
        else ExactAccess.ofProc? p (fun n => before[n]?.bind (·.get))
      found := found.insert name query
  return found

private def importedBounds (ctx : EffectContext) (p : CheckedProc) : Option ReturnBounds.Summary := do
  let some (.linked w) := p.decl.nativeLeaf | none
  (ctx.lookup p.decl.name p.decl.args.length).indices.bind (·.forCall p.decl w.symbol)

structure EffectPlan where
  private order : Thunk (List Component)
  private procedures : Thunk (Std.HashMap String CheckedProc)
  private accesses : Thunk Accesses
  private summaries : Thunk Summaries
  private indices : Thunk ReturnBounds.Index
  private inputs : InputPlan
  private ctx : EffectContext

def EffectPlan.imageCount? (plan : EffectPlan) := plan.ctx.imageCount?

def EffectPlan.build (graph : Checked) (inputs : InputPlan)
    (ctx : EffectContext := {}) : EffectPlan :=
  let order := Thunk.mk fun _ => components graph
  let accesses := Thunk.mk fun _ => indexAccesses order.get ctx
  let procedures := Thunk.mk fun _ => graph.proceduresByName
  let forwarding := ScalarInputs.Forwarding.indexed graph procedures
  let keptScalar := fun n i => (forwarding.find? n).any (ScalarInputs.acceptsReadOnly graph · i forwarding)
  ⟨order,procedures,accesses,Thunk.mk (fun _ => indexSummaries keptScalar order.get inputs ctx accesses (fun n => procedures.get[n]?)),
    Thunk.mk (fun _ => ReturnBounds.Index.assemble (order.get.map (·.members)) (importedBounds ctx) inputs), inputs,ctx⟩

/-- Visit nonrecursive workers in the same callee-first order as their summaries. -/
def EffectPlan.foldAcyclic (plan : EffectPlan) (f : α → CheckedProc → α) (init : α) : α :=
  plan.order.get.foldl (fun acc c => if c.recursive then acc else c.members.foldl f acc) init

def EffectPlan.procedure? (plan : EffectPlan) (name : String) := plan.procedures.get[name]?

/-- Local and published accesses carry the same result and ordinary-exit contract. -/
def EffectPlan.exactAccess? (plan : EffectPlan) (name : String) : Option ExactAccess :=
  (plan.accesses.get[name]?).bind (·.get)

def EffectPlan.writtenActuals (plan : EffectPlan) (name : String) (args : List Nat) :=
  plan.inputs.writes name args

def EffectPlan.summary (plan : EffectPlan) (name : String) (arity := 0) : CallSummary :=
  (plan.summaries.get[name]?).elim (plan.ctx.lookup name arity) (·.get)

/-- A checked boundary separates input storage. Forward fields only
    while their root, descriptor and backing allocation remain stable. -/
def EffectPlan.stableFields? (plan : EffectPlan) (name : String) : Option (Nat → Bool) := do
  guard plan.ctx.admittedFields
  let effects := (plan.summary name).during
  guard (!(effects.external || effects.allocation || effects.release))
  let changes := effects.writes ||| effects.descriptors
  return fun i => !changes.testBit i

def EffectPlan.returned (plan : EffectPlan) (name : String) (ok : Bool) : ReturnBounds.Row :=
  plan.indices.get.lookup name ok

theorem EffectPlan.source_index (graph : Checked) (inputs : InputPlan) (ctx : EffectContext)
    (source : ∀ q ∈ graph.procs, 0 < q.code.size → q.decl.nativeLeaf = none) :
    ∃ order imports, (EffectPlan.build graph inputs ctx).returned = (ReturnBounds.Index.assemble order imports inputs).lookup ∧
      ∀ batch ∈ order, ∀ q ∈ batch, (0 < q.code.size → imports q = none) ∧ q ∈ graph.procs := by
  refine ⟨(components graph).map (·.members), importedBounds ctx, ?_,?_⟩
  · funext name b
    simp only [returned,build,Thunk.get]
  intro batch h q present
  obtain ⟨part,component,rfl⟩ := List.mem_map.mp h
  obtain ⟨ids,_,rfl⟩ := List.mem_map.mp component
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp present
  have member : q ∈ graph.procs := List.mem_of_getElem? (by simpa using hit)
  exact ⟨fun inside => by simp [importedBounds,source q member inside],member⟩

def EffectPlan.published (plan : EffectPlan) (name symbol : String) : CallSummary :=
  let indices := (plan.indices.get[name]?.bind (·.get)).map fun row => {row with worker := symbol}
  {plan.summary name with indices}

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
