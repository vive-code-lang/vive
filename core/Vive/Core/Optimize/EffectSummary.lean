-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.CallTargets
import Vive.Core.IR.AmbientSignature
import Vive.Core.Check.PlaceKeys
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
  let preserved := Analysis.Indexed.foldl (d.args.drop first) 0 fun mask j s =>
    if s.live && (s.ty matches .named .. | .array ..) && !Foreign.editsInput d s &&
        d.liveOnExit true s && d.liveOnExit false s then mask ||| bit (j+first) else mask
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
        inputs.withFixedDescriptors name args.length windows fun fixed =>
          Analysis.Indexed.foldl args start fun (src,dst) pos i =>
            let ty := slots[i]!.ty
            if ty.isScalar then (src,dst) else
              (i :: src,if ty.isByteView && fixed pos then dst else i :: dst)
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

private structure Visits where
  rows : Array EffectTransfer
  live : Array Instr
  preds : Array (List Nat)
  ends : Array BitMask
  work : List Nat

/-- Query only reachable operations. A back edge to a gray vertex can diverge.
    Each site can subsequently gain at most two exit bits. -/
private def walk (cursor : EffectCursor) (code : Array Instr) : Array EffectTransfer × Array Instr × Array BitMask × Bool := Id.run do
  let n := code.size
  let mut reached : Visits := ⟨.emptyWithCapacity n,.emptyWithCapacity n,.replicate n [],.replicate n 0,[]⟩
  let mut colors := Array.replicate n (0 : Nat)
  let mut cycle := false
  let mut stack : Vive.ControlFlow.Forest.Stack := [.ofNat 0]
  while true do
    let item :: rest := stack | break
    stack := rest
    match item with
    | .negSucc pc => colors := colors.set! pc 2
    | .ofNat pc =>
      if colors[pc]! == 1 then cycle := true
      else if colors[pc]! == 0 then
        let ins := code[pc]!
        let row := cursor.instruction ins
        let ⟨rows,live,preds,ends,work⟩ := reached
        colors := colors.set! pc 1
        let (pending,preds) := row.next.foldl (fun (st,ps) (dst,_) =>
          (Int.ofNat dst :: st,ps.modify dst (pc :: ·))) (Int.negSucc pc :: stack,preds)
        stack := pending
        let (ends,work) := match ins with
          | .ret ok => (ends.set! pc (if ok then 1 else 2),pc :: work)
          | _ => (ends,work)
        reached := ⟨rows.push row,live.push ins,preds,ends,work⟩
  let ⟨rows,live,preds,initial,roots⟩ := reached
  let mut ends := initial
  let mut work := roots
  while true do
    let pc :: rest := work | break
    work := rest
    for src in preds[pc]! do
      let joined := ends[src]! ||| ends[pc]!
      if joined != ends[src]! then
        ends := ends.set! src joined
        work := src :: work
  return (rows,live,ends,cycle)

/-- Ambient leaves have a checked scalar signature. Evaluation can observe
    rounding, set flags or math-library errno, and trap. Range checks and a
    missing binary16 capability refuse before evaluation. -/
private def ambientSummary (op : AmbientOp) : CallSummary :=
  let fallible := match op with
    | .fromBinary16Bits _ | .toBinary16Bits _ => true
    | .truncI32 _ | .truncI64 _ | .truncU32 _ | .truncU64 _ => true
    | _ => op.argumentKinds.toOption.get!.any fun k => k matches .i32 | .u32
  let fp : Footprint := {fpEnvironment := true}
  {success := some fp, refusal := if fallible then some {} else none, during := fp, mayFault := true}

private structure SummaryContext where
  keptScalar : String → Nat → Bool
  inputs : InputPlan
  base : EffectContext
  lookup : String → Option CheckedProc

/-- Opening a product and rejoining its fields in place need not change
    the caller's value. Look through those transfers to each field's home. -/
private def unchangedPartitions (c : SummaryContext) (slots : Array Slot) (p : CheckedProc) (live : Array Instr)
    (rows : Array EffectTransfer) (candidates : BitMask) : BitMask := Id.run do
  unless candidates != 0 && slots.any (fun s => s.placeHome.any fun h => candidates.contains h.1) do return 0
  let roots := Slot.indexHomes slots id fun roots parent _ => roots[parent]!
  let root := fun i : Nat => roots[i]!
  let mut opened := 0
  let mut changed := 0
  for h : k in [:live.size] do
    let .step op .. := live[k] | continue
    match op with
    | .pack dst fs | .unpack dst fs =>
      if Check.partition (slots[·]!) dst fs then
        let i := root dst
        let s := slots[i]!
        if candidates.contains i && s.live && p.decl.liveOnExit true s && p.decl.liveOnExit false s then
          opened := opened ||| bit i
        continue
    | .call name _ args _ =>
      changed := Analysis.Indexed.foldl args changed fun m j i =>
        let owner := root i
        if !candidates.contains owner then m else
        let writes := if slots[i]!.ty.isScalar then
            owner != i && !(c.inputs.getD name []).contains j && !c.keptScalar name j
          else rows[k]!.during.descriptors.contains i
        if writes then m ||| bit owner else m
      continue
    | _ => pure ()
    changed := op.foldOperands changed (fun m role i =>
      if (role matches .write | .update | .take | .clear) && candidates.contains (root i)
        then m ||| bit (root i) else m) fun m _ => m
  return BitMask.without opened changed

private def summarize (c : SummaryContext) (p : CheckedProc) (ctx : EffectContext) : CallSummary := Id.run do
  if let some (.ambient op) := p.decl.nativeLeaf then return ambientSummary op
  if p.decl.nativeLeaf matches some (.external _) | some (.indirect _) then return providerSummary p.decl
  if p.decl.nativeLeaf.isSome || p.code.isEmpty then return CallSummary.unknown p.decl.args.length
  let slots := p.decl.slots.toArray
  let cursor : EffectCursor := ⟨ctx,c.inputs,slots,p.graph.calls⟩
  let (rows,live,ends,cycle) := walk cursor p.code
  let mut yes : Footprint := {}
  let mut no : Footprint := {}
  let mut indexedSlots := 0
  let mut result : CallSummary := {mayDiverge := cycle}
  let arrays := Analysis.Indexed.foldl p.decl.args 0 fun m i s =>
    if s.live && (s.ty matches .array ..) then m ||| bit i else m
  for h : k in [:rows.size] do
    let row := rows[k]
    indexedSlots := indexedSlots ||| row.indexedReads
    -- Direct array writes replace inline values without changing the array's
    -- extent. Calls already distinguish these from writes to detached copies.
    let during := if arrays == 0 || (live[k]! matches .step (.call ..) ..) then row.during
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
  let edges := if result.during.reads == 0 && result.during.writes == 0 then #[] else payloadSources p slots c.inputs
  let backing := payloadInputs edges slots arity
  let during := exportFootprint backing arity result.during
  -- Reuse backing origins when the prefix and an exit observe the same mask.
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
    during}
  return contract.preserving (unchangedPartitions c slots p live rows contract.during.descriptors)

/-- Returning paths and effects grow monotonically from the empty set. An
    intra-component call may diverge even before a returning path is known. -/
private def recursiveSummaries (c : SummaryContext) (members : List CheckedProc) (outside : EffectContext) :
    Std.HashMap String CallSummary := Id.run do
  let mut rows := Std.HashMap.ofList (members.map fun p => (p.decl.name, {mayDiverge := true : CallSummary}))
  let bodies := members.toArray
  let mut callers : Std.HashMap String (List (Fin bodies.size)) := {}
  let mut pending := List.finRange bodies.size
  for i in pending do
    let p := bodies[i]
    for (callee,_) in (p.graph.flow.get.toOption.map (·.calls)).getD [] do
      if rows.contains callee then callers := callers.alter callee fun uses => some (i :: uses.getD [])
  let mut queued := Array.replicate bodies.size true
  while true do
    let i :: rest := pending | break
    pending := rest
    queued := queued.set! i false
    let p := bodies[i]
    let s := summarize c p {outside with lookup := fun n k => (rows[n]?).getD (outside.lookup n k)}
    let s := {s with mayDiverge := true}
    if rows[p.decl.name]! != s then
      rows := rows.insert p.decl.name s
      for caller in callers.getD p.decl.name [] do
        unless queued[caller]! do
          queued := queued.set! caller true
          pending := caller :: pending
  return rows

open EffectPlan (Component Workers)

private def components (graph : Checked) : List Component :=
  let procs := graph.procs.toArray
  let ids := Optimizer.workerIds graph
  let calls := procs.map fun p =>
    (p.graph.flow.get.toOption).elim [] fun flow => flow.calls.filterMap (fun (n,_) => ids[n]?)
  (Vive.ControlFlow.components? calls).get!.map fun members =>
    ⟨members.filterMap (procs[·]?), members.length > 1 || members.any fun i => calls[i]!.contains i⟩

/-- Both queries see the same callee-first snapshot. Exact access may
    forward only through earlier components, so a recursive group can
    still compute its effect fixed point independently. -/
private def indexWorkers (order : List Component) (c : SummaryContext) : Workers := Id.run do
  let mut known : Workers := {}
  for component in order do
    -- Leaves query no local workers. Let insertion reuse the previous tree.
    let leaf := component.members.all fun p => p.graph.flow.get.toOption.any (·.calls.isEmpty)
    let before : Workers := if leaf then {} else known
    let fixed := if component.recursive then some (deferredIndex fun _ =>
      recursiveSummaries c component.members {c.base with lookup := before.lookup c.base}) else none
    for p in component.members do
      let name := p.decl.name
      let worker : Thunk EffectPlan.Worker := Thunk.mk fun _ =>
        if p.decl.nativeLeaf matches some (.linked _) then
          let imported := c.base.lookup name p.decl.args.length
          ⟨imported.exactAccess,Thunk.pure imported⟩
        else
          let access := ExactAccess.ofProc? p before.access?
          -- Intra-component transfers read effects, never access metadata.
          -- Publish the single-access result when the effect summary is ready.
          let full := Thunk.mk fun _ =>
            let summary : CallSummary := match fixed with
              | some rows => rows.get[name]!
              | none =>
                let s := summarize c p {c.base with lookup := before.lookup c.base}
                if s.success.any (fun (e : Footprint) => !e.external && e.descriptors != 0) then
                  {s with split? := LoanSplit.infer c.lookup p}
                else s
            {summary with exactAccess := access}
          ⟨access,full⟩
      known := known.insert name worker
  return known

private def importedBounds (ctx : EffectContext) (p : CheckedProc) : Option ReturnBounds.Summary := do
  let some (.linked w) := p.decl.nativeLeaf | none
  (ctx.lookup p.decl.name p.decl.args.length).indices.bind (·.forCall p.decl w.symbol)

def EffectPlan.build (graph : Checked) (inputs : InputPlan)
    (ctx : EffectContext := {}) : EffectPlan :=
  let order := Thunk.mk fun _ => components graph
  let procedures := Thunk.mk fun _ => graph.proceduresByName
  let forwarding := ScalarInputs.Forwarding.indexed graph procedures
  let keptScalar := fun n i => (forwarding.find? n).any (ScalarInputs.acceptsReadOnly graph · i forwarding)
  let users := if ctx.hostEntry then
      Thunk.mk fun _ =>
        let observers := graph.procs.filterMap fun p =>
          if p.code.any (· matches .step (.protocol _) ..) then some p.decl.name else none
        callerClosure graph.procs observers
    else Thunk.pure {}
  ⟨order,procedures,Thunk.mk (fun _ => indexWorkers order.get ⟨keptScalar,inputs,ctx,fun n => procedures.get[n]?⟩),
    Thunk.mk (fun _ => ReturnBounds.Index.assemble (order.get.map (·.members)) (importedBounds ctx) inputs), inputs,ctx,users⟩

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
