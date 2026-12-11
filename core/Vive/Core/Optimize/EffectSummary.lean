-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.IR.AmbientSignature
import Vive.Core.Check.PlaceState
import Vive.Core.ScalarInputs
import Vive.Core.Optimize.CallPlan
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.ReturnBounds
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Optimize.EarlySuccess
import Vive.Core.Optimize.ExactAccess
import Vive.Core.Optimize.LoanSplit
import Vive.ControlFlow.Forest

namespace Vive.Core

open BitMask (bit)

/-- Remove descriptor changes for places whose value is preserved. Writes
    through handles and all other effects of a provider remain observable. -/
private def CallSummary.preserving (s : CallSummary) (mask : Nat) : CallSummary :=
  if mask == 0 then s else
    let keep := fun (e : Footprint) => {e with descriptors := e.descriptors.without mask}
    {s with success := s.success.map keep, refusal := s.refusal.map keep, during := keep s.during}

private def providerSummary (d : Proc) : CallSummary :=
  -- The leading callback context or indirect receiver is passed as state.
  let first := if d.callback.isSome || (d.nativeLeaf matches some (.indirect _)) then 1 else 0
  let preserved := ((d.args.drop first).zipIdx first).foldl (fun mask (s,i) =>
    if s.live && (s.ty matches .named .. | .array ..) && !Foreign.editsInput d s &&
        d.liveOnExit true s && d.liveOnExit false s then mask ||| bit i else mask) 0
  (CallSummary.unknown d.args.length).preserving preserved

/-- Trace a payload back through moves, projections and calls. A transfer
    with several sources and destinations shares one list of sources. -/
private def payloadSources (p : CheckedProc) (slots : Array Slot) (inputs : InputPlan) : Array (List Nat) := Id.run do
  let mut edges := Array.replicate slots.size []
  for ins in p.code do
    let .step op .. := ins | continue
    let start : List Nat × List Nat := ([],[])
    let (sources,targets) := match op with
      | .call name _ args windows =>
        let retained := inputs.getD name []
        args.zipIdx.foldl (init := start) fun (src,dst) (actual : Nat × Nat) =>
          let (i,pos) := actual
          let ty := slots[i]!.ty
          if ty.isScalar then (src,dst) else
            -- Lending a window or passing a descriptor by value preserves
            -- its backing. Payload writes still belong to that actual.
            let stays := ty.isByteView && (retained.contains pos || windows.any (·.position == pos))
            (i :: src,if stays then dst else i :: dst)
      | _ => op.foldOperands start (fun (src,dst) role i =>
        if slots[i]!.ty.isScalar then (src,dst) else
          (if role matches .read | .take | .update | .address then i :: src else src,
           if role matches .write | .update then i :: dst else dst)) fun acc _ => acc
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
private def payloadInputs (edges : Array (List Nat)) (slots : Array Slot) (arity : Nat) (seen : BitMask) : BitMask := Id.run do
  if seen == 0 then return 0
  let mut marked := Array.replicate edges.size false
  let mut work := []
  for i in [:slots.size] do
    if seen.contains i then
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

private def exportFootprint (backing : BitMask → BitMask) (arity : Nat) (e : Footprint) : Footprint :=
  let reads := backing e.reads
  let writes := if e.writes == e.reads then reads else backing e.writes
  {e with reads, writes, descriptors := e.descriptors &&& BitMask.full arity}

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
private def returning (p : CheckedProc) (rows : Array EffectTransfer) (live : Array Nat) : Array BitMask := Id.run do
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
private def unchangedPartitions (slots : Array Slot) (inputs : InputPlan) (p : CheckedProc) (live : Array Nat)
    (rows : Array EffectTransfer) (keptScalar : String → Nat → Bool) (candidates : BitMask) : BitMask := Id.run do
  unless candidates != 0 && slots.any (fun s => s.placeHome.any fun h => candidates.contains h.1) do return 0
  -- Parents precede children. Only the root matters here, even for deep paths.
  let mut roots := Array.emptyWithCapacity slots.size
  for s in slots do
    let i := match s.placeHome with | some (parent,_) => roots[parent]! | none => roots.size
    roots := roots.push i
  let root := fun i : Nat => roots[i]!
  let mut opened := 0
  let mut changed := 0
  for pc in live do
    let .step op .. := p.code[pc]! | continue
    match op with
    | .pack dst fs | .unpack dst fs =>
      if Check.partition (slots[·]!) dst fs then
        let i := root dst
        let s := slots[i]!
        if candidates.contains i && s.live && p.decl.liveOnExit true s && p.decl.liveOnExit false s then
          opened := opened ||| bit i
        continue
    | .call name _ args _ =>
      for (i,j) in args.zipIdx do
        unless candidates.contains (root i) do continue
        let writes := if slots[i]!.ty.isScalar then
          root i != i && !(inputs.getD name []).contains j && !keptScalar name j
          else rows[pc]!.during.descriptors.contains i
        if writes then
          changed := changed ||| bit (root i)
      continue
    | _ => pure ()
    changed := op.foldOperands changed (fun m role i =>
      if (role matches .write | .update | .take | .clear) && candidates.contains (root i)
        then m ||| bit (root i) else m) fun m _ => m
  return BitMask.without opened changed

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
    indexedSlots := indexedSlots ||| row.indexedReads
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
      if ends[dst]!.contains 0 then yes := yes.join e
      if ends[dst]!.contains 1 then no := no.join e
  let arity := p.decl.args.length
  let edges := if result.during.reads == 0 && result.during.writes == 0 then #[] else payloadSources p slots inputs
  let backing := payloadInputs edges slots arity
  let during := exportFootprint backing arity result.during
  -- Both exits often observe the same sets as the whole prefix. Reuse
  -- their input origins even when the exits differ in other effects.
  let origins := fun mask =>
    if mask == result.during.reads then during.reads
    else if mask == result.during.writes then during.writes
    else backing mask
  let indexed := origins indexedSlots
  let formal := exportFootprint origins arity
  let contract := {result with
    earlySuccess? := EarlySuccess.ofProc? p
    indexedReads? := if indexed == 0 then none else some indexed
    success := if ends[0]!.contains 0 then some (formal yes) else none
    refusal := if ends[0]!.contains 1 then some (formal no) else none
    during, exactAccess := access p.decl.name}
  return contract.preserving (unchangedPartitions slots inputs p live rows keptScalar contract.during.descriptors)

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

open EffectPlan (Component Accesses Summaries)

private def components (graph : Checked) : List Component :=
  let procs := graph.procs.toArray
  let ids := Optimizer.workerIds graph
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
    let fixed := deferredIndex fun _ => recursiveSummaries keptScalar members inputs access ctx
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

def EffectPlan.build (graph : Checked) (inputs : InputPlan)
    (ctx : EffectContext := {}) : EffectPlan :=
  let order := Thunk.mk fun _ => components graph
  let accesses := Thunk.mk fun _ => indexAccesses order.get ctx
  let procedures := Thunk.mk fun _ => graph.proceduresByName
  let forwarding := ScalarInputs.Forwarding.indexed graph procedures
  let keptScalar := fun n i => (forwarding.find? n).any (ScalarInputs.acceptsReadOnly graph · i forwarding)
  ⟨order,procedures,accesses,Thunk.mk (fun _ => indexSummaries keptScalar order.get inputs ctx accesses (fun n => procedures.get[n]?)),
    Thunk.mk (fun _ => ReturnBounds.Index.assemble (order.get.map (·.members)) (importedBounds ctx) inputs), inputs,ctx⟩

/-- Plan one procedure with no retained inputs or linked worker contracts. -/
def EffectPlan.standalone (p : CheckedProc) : EffectPlan :=
  build {records := [], procs := [p]} {}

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

end Vive.Core
