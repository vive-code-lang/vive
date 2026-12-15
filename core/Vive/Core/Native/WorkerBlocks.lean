-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask.Indices
import Vive.Core.Native.ChannelLoop
import Vive.Core.Native.Debug
import Vive.Core.Native.Instructions
import Vive.Core.Native.LinearByteFold
import Vive.Core.Native.LoopAffine
import Vive.Core.Native.LoopFma
import Vive.Core.Native.LoopLanes
import Vive.Core.Native.LoopMemory
import Vive.Core.Native.LoopOrdered
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.RepeatedLanes
import Vive.Core.Native.Scan
import Vive.Core.Native.StructuredLoop
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.Loops.Columns
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.WordDemand
import Vive.Core.WordNarrow.Plan

/-! Build a worker's instruction stream for each selected target. -/
namespace Vive.Core.Native
open Vive.C (Statement label go)
open Optimizer.Workers (SelectedFrame)

private def Emitter.countShifts (e : Emitter) (loop : ShiftRuns.Loop p head) : Statement :=
  let word := e.place loop.word
  let acc := e.place loop.accumulator
  let step := e.arg (.lit loop.increment)
  -- The subtraction is in [0,64]. The unsigned step keeps the product modular.
  let count := "(64 - (int64_t)vv_clz64(" ++ word ++ "))"
  "if (" ++ word ++ " != 0) { " ++ acc ++ " += " ++ count ++ " * " ++ step ++ "; " ++
    word ++ " = 0; } " ++ go loop.finish

private def Emitter.instruction (e : Emitter) (plans : List (List Nat)) (pc : Nat) (ins : Instr)
    (mode : Optimizer.Body) (access : Option (GuardedAccess e.proc e.elisions.descriptors)) :
    Result Statement :=
  match ins with
  | .step op yes no => Instructions.emitOp e plans pc op yes no mode access
  | .jump dst => pure (go dst)
  | .ret ok => pure (.text s!"return {ok};")
  | .fault => e.faultJump plans pc []

private def versionGate (v : Optimizer.Version p) (n : Nat) : Nat :=
  (match v.guard with | .iteration _ => n | .entry _ => 2*n) + v.header

/-- The fast copy uses the same instruction renderer as its fallback. Its
    additional bounds facts hold only after the lowering plan's guard. -/
private def Emitter.versionBody (e : Emitter) (v : Optimizer.Version e.proc)
    (code : List (Instr × Nat)) (plans : List (List Nat)) (redirect : Nat → Statement → Statement) :
    Result (List Statement) := do
  let n := e.proc.code.size
  let gate := versionGate v n
  let (pass, test) := match v.guard with
    | .iteration g =>
      let i := e.place g.index
      let tests := (i ++ " < " ++ e.arg g.limit) :: g.owners.map (fun s => i ++ " < " ++ e.place s ++ ".len")
      (n + v.region.first, String.intercalate " && " tests)
    | .entry g =>
      let limit := e.arg g.limit
      (n + v.header, e.place g.index ++ " <= " ++ limit ++ " && " ++ limit ++ " < " ++ e.place g.owner ++ ".len")
  let mut hot := [e.atPC v.header (Statement.mark (label gate) ++ " if (" ++ test ++ ") " ++ go pass ++ " " ++ go v.header)]
  for (ins,pc) in code do
    unless v.region.contains pc do continue
    let shifted := ins.retarget (v.region.target v.header n (gate != n+v.header) true pc)
    let stmt ← e.instruction plans pc shifted .ordinary (GuardedAccess.version? v pc)
    hot := e.atPC pc (Statement.mark (label (n+pc)) ++ " " ++ redirect pc stmt) :: hot
  return hot.reverse

structure WorkerCode where
  declarations : Statement
  first : Statement
  blocks : List Statement
  auxiliary : Statement

private def entryGate (pc : Nat) := label pc ++ "_entry"

/-- Each guarded loop names its entry and the source PCs that can
    jump directly to its scalar body. -/
private structure BlockPlan (e : Emitter) where
  choice : Loops.Selection e.proc e.storedWords
  mode : Optimizer.Body
  cleanups : List (List Nat)
  declarations : Array Statement
  counted : Array (CountedAccess.Loop e.proc e.storedWords) := #[]
  versions : Array (Optimizer.Version e.proc) := #[]
  gates : Std.HashMap String (String × (Nat → Bool)) := {}
  spanSites : GuardedAccess.Sites e.proc e.elisions.descriptors := {}
  rowGates : Std.HashMap Nat Statement := {}
  opens : Std.HashSet Nat
  closes : Std.HashSet Nat
  sharedFP : Bool
  alternatives : Thunk (Std.HashMap Nat Nat)

private def BlockPlan.enter (b : BlockPlan e) (source : Option Nat) (name : String) : String :=
  match b.gates[name]? with
  | some (gate,inside) => if source.any inside then name else gate
  | none => name

private def BlockPlan.redirect (b : BlockPlan e) (pc : Nat) (stmt : Statement) : Statement :=
  if b.gates.isEmpty then stmt else stmt.mapJumps (b.enter (some pc))

private def BlockPlan.add {e : Emitter} (b : BlockPlan e) (o : Loops.Offer e.proc e.storedWords) :
    Result (BlockPlan e) := do
  if let .lanes plan := o.implementation then
    if LoopLanes.unreachableScan e plan (b.choice.minimumTrips o.entry) then return b
  let b := if let some repeats := o.scalarEdges? e.loops.info then
      {b with gates := b.gates.insert (label o.entry) (entryGate o.entry,repeats)}
    else b
  match o.implementation with
  | .lanes plan =>
    let b := match e.loops.columns? e.effects b.choice plan with
      | none => b
      | some series =>
        let rows := RepeatedLanes.seededTile e plan series.update series.tile series.finish
        {b with rowGates := b.rowGates.insert plan.header rows}
    let info := e.loops.info
    let some parent := (info.atHeader? plan.header).bind (fun r => r.parent.bind info.atHeader?) | return b
    if b.choice.covered parent.header then return b
    let some m := plan.pitched? parent.header | return b
    let body ← RepeatedLanes.pitched e plan m b.cleanups b.mode (b.choice.minimumTrips o.entry)
    return {b with
      gates := b.gates.insert (label m.header) (entryGate m.header,parent.contains)
      rowGates := b.rowGates.insert m.header body}
  | .ordered (.shared r c) =>
    let flag := GuardedAccess.spanFlag r.header
    let sites := if holds : c.supported e.elisions.descriptors then
        c.spans.attach.foldl (fun sites access => GuardedAccess.shared sites c holds access) b.spanSites
      else b.spanSites
    return {b with spanSites := sites, declarations := b.declarations.push s!"  bool {flag} = false;"}
  | .version v =>
    let gate := label (versionGate v e.proc.code.size)
    let inside := fun pc => pc == v.header || v.region.contains pc
    return {b with versions := b.versions.push v, gates := b.gates.insert (label v.header) (gate,inside)}
  | .lap (.fitted l) => return {b with counted := b.counted.push l}
  | _ => return b

private def Emitter.planBlocks (e : Emitter) (sites : List Parallel.Site) (cleanups : List (List Nat))
    (mode : Optimizer.Body) (choice : Loops.Selection e.proc e.storedWords) : Result (BlockPlan e) := do
  let floating := choice.chosen.any fun o => match o.implementation with
    | .lanes plan => plan.body.terms.any (·.changesFPStatus)
    | _ => false
  let sharedFP := if floating then
      let during := (e.effects.summary e.proc.decl.name).during
      !(during.external || during.allocation || during.release)
    else false
  let declarations := if sharedFP then #[Statement.text "  const uint64_t worker_env = vv_ieee_group();"] else #[]
  let alternatives := Thunk.mk fun _ => LoopOrdered.alternatives choice
  let sequential := e.loopLowering && sites.isEmpty
  let nests := if sequential then
    e.loops.fixedNests.filter fun (head,back) => !choice.covered head && !choice.covered back
    else #[]
  let opens := Std.HashSet.ofList (nests.toList.map Prod.fst)
  let closes := Std.HashSet.ofList (nests.toList.map Prod.snd)
  let mut b ← choice.chosen.foldlM BlockPlan.add {choice, mode, cleanups, declarations, opens, closes, sharedFP, alternatives}
  unless sequential do return b
  -- Resizing slots keeps data, occupancy, length and capacity live across
  -- calls. A separate entry test lets C keep just one remaining count
  -- when the calls never see the index. Both edges use the checked test.
  for r in e.loops.info.regions, f in e.loops.facts do
    let head := r.header
    if !r.children.isEmpty || choice.covered head then continue
    let #[back] := r.latches | continue
    let some trip := f.trip | continue
    unless trip.test == head && decide trip.UnitAscent do continue
    let index := trip.counter
    unless r.members.all (fun pc => pc == head || match e.proc.code[pc]! with
        | .jump _ => true
        | .step op .. => if op matches .call .. then SlotUse.disjoint index op
                         else (WordUpdate.read? e.proc pc).any fun u => u.slot == index && u.delta == 1
        | _ => false) do continue
    let effects := f.effects.get.continuing
    unless effects.allocation do continue
    let edited := BitMask.indices e.slots.size (effects.descriptors &&& effects.writes)
    unless edited.any (fun i => match e.slots[i]!.ty with
        | .slots _ => true
        | .named name args => (e.graph.findRecord? name).any fun r =>
            (r.fieldsAt args).any fun field => (field.ty matches .slots _)
        | _ => false) do continue
    let guard ← e.instruction cleanups head e.proc.code[head]! mode b.spanSites[head]?
    b := {b with gates := b.gates.insert (label head) (label head ++ "_lap_entry", (· == back))
                 rowGates := b.rowGates.insert head (guard ++ "\n")}
  return b

/-- Prepend the optimized entry to the original block. Internal jumps can
    still reach the original block without repeating the preflight. -/
private def BlockPlan.withEntry {e : Emitter} (b : BlockPlan e) (i : Nat)
    (implementation : Option (Loops.Implementation e.proc e.storedWords)) (body : Statement) :
    Result Statement := do
  let mark := Statement.mark (label i) ++ " "
  let original := mark ++ body
  let gate := fun (fast : Statement) => Statement.mark (entryGate i) ++ " " ++ fast
  let before := fun (fast : Statement) => gate fast ++ "\n" ++ original
  let run := fun (fast : Statement) =>
    if b.gates.contains (label i) then before fast else mark ++ (fast ++ "\n" ++ body)
  match implementation with
  | some (.ordered plan) =>
    return before (← LoopOrdered.render e b.cleanups b.mode plan (b.choice.minimumTrips i))
  | some (.lanes plan) =>
    unless b.gates.contains (label i) do return original
    let minimum := b.choice.minimumTrips i
    let repeated ← RepeatedLanes.render e plan b.cleanups b.mode minimum
    let worker ← match LoopOrdered.planes? e b.cleanups b.mode b.choice b.alternatives plan with
      | some full => full
      | none => pure (Statement.text (LoopLanes.render e plan minimum b.sharedFP))
    return before (b.rowGates.getD i (.text "") ++ repeated ++ worker)
  | some (.exchange loop) => return before (e.exchangeRun loop)
  | some (.move loop) => return run (e.byteMove loop)
  | some (.copy site) => return before (e.boundedCopy site)
  | some (.repeatStore loop) => return run (e.repeatedStore loop)
  | some (.lap (.fitted loop)) => return before (e.countedGate loop)
  | some (.finiteFma row) => return before (e.finiteLoop row)
  | some (.record words plan) => return before (Statement.text (e.recordGate words plan))
  | some (.callLanes cases) =>
    let fallback ← LoopOrdered.displaced e b.cleanups b.mode b.choice b.alternatives i
    return before (LoopLanes.renderChoices e cases (b.choice.minimumTrips i) fallback)
  | some (.splitLanes split) =>
    return before (LoopLanes.renderSplit e split (b.choice.minimumTrips i))
  | some (.channels plan) => return before (ChannelLoop.render e plan)
  | some (.affine plan) => return gate (← affineLoop e plan original b.cleanups)
  | some (.lap (.peeled trip)) => return before (← e.shortLap b.cleanups b.mode trip)
  | _ =>
    if let some rows := b.rowGates[i]? then
      return Statement.mark (b.enter none (label i)) ++ " " ++ rows ++ original
    return original

/-- A fused load advances the first PC eligible for another load group.
    Interior PCs remain available as targets for other incoming edges. -/
private def BlockPlan.block {e : Emitter} (b : BlockPlan e) (ins : Instr) (i next : Nat) :
    Result (Statement × Nat) := do
  let mut next := next
  let implementation := b.choice.implementationAt? i
  let stmt ← match ins, implementation with
    | .step .., some (.counterCycle (.advance key)) =>
      let index := e.place key.index
      let limit := e.arg key.limit
      pure (Statement.text s!"if ({index} < {limit}) {index} = {limit}; " ++ go key.finish)
    | .step .., some (.counterCycle (.jump target)) => pure (go target)
    | _, _ => e.instruction b.cleanups i ins b.mode b.spanSites[i]?
  let mut scalar := match implementation with
    | some (.linearFold loop) => e.linearByteFold loop ++ "\n" ++ stmt
    | some (.countShifts loop) => e.countShifts loop
    | _ => stmt
  if i ≥ next then
    if let .step (.load _ source (.lit _)) _ failure := ins then
      if let some group := LoadRuns.atPC? e.proc source i failure then
        scalar ← e.fastLoads group scalar
        next := i + group.reads.length
  let text := if let some (.scan scan) := implementation then Scan.render e i scan scalar else scalar
  let text := if b.closes.contains i then Statement.text "continue; }"
    else if b.opens.contains i then
      Statement.text (";\n#if defined(__clang__) && " ++ Target.speed ++
        "\n#pragma clang loop unroll(enable)\n#endif\nfor (;;) {\n") ++ text
    else text
  let text ← b.withEntry i implementation text
  return (b.redirect i text,next)

def Emitter.bodyCode (e : Emitter) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (mode : Optimizer.Body)
    (choice : Loops.Selection e.proc e.storedWords) : Result WorkerCode := do
  let b ← e.planBlocks sites plans mode choice
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    if sites.any (fun s => s.inside i) then continue
    let (text,cursor) ← b.block ins i next
    body := body.push (e.atPC i text)
    next := cursor
  let countedBodies ← b.counted.toList.mapM (e.countedBody plans mode b.redirect)
  let fast ← b.versions.toList.mapM (fun v => e.versionBody v code plans b.redirect)
  return ⟨Statement.join "\n" b.declarations.toList, .jump (b.enter none (label 0)), body.toList,
    Statement.join "\n" (fast.flatten ++ countedBodies)⟩

/-- Conditional code shares ordinary blocks, fallbacks and cleanup labels
    across target profiles. Label use is tracked through the alternatives. -/
def WorkerCode.under (test : String) (a b : WorkerCode) : WorkerCode :=
  let branch := fun x y => if x == y then x else Statement.target test x y
  ⟨branch a.declarations b.declarations, branch a.first b.first, a.blocks.zipWith branch b.blocks,
    branch a.auxiliary b.auxiliary⟩

/-- Reserve the named operands of calls, loans and IEEE scalar operations.
    Other bounded loop accumulators can use 32-bit locals. -/
def Emitter.wordStorage (e : Emitter) : WordNarrow.Selection :=
  if e.debugInfo.isSome || e.narrowWords.isEmpty || e.loops.info.regions.isEmpty ||
      e.proc.decl.nativeLeaf.isSome then e.lowWords else
    let reserved := Thunk.mk fun _ => e.proc.code.foldl reserve {}
    let extra := (accumulators e).filter fun i =>
      e.narrowWords.contains i && !e.lowWords.contains i && !reserved.get.contains i
    if extra.isEmpty then e.lowWords else
      let mask := if e.lowWords.isEmpty then Array.replicate e.narrowWords.mask.size false else e.lowWords.mask
      { e.lowWords with mask := extra.foldl (fun slots i => slots.setIfInBounds i true) mask }
where
  exposes : Op → Bool
    | .scalar _ expr => expr.floating
    | .call .. | .openWindow .. | .endLoans .. | .openSlice .. | .openSpan .. |
      .borrow .. | .borrowCell .. => true
    | _ => false
  reserve (ids : Std.HashSet Nat) : Instr → Std.HashSet Nat
    | .step op .. =>
      if exposes op then SlotUse.fold op ids (fun s _ i => s.insert i) else ids
    | _ => ids
  accumulators (e : Emitter) : List Nat := Id.run do
    let info := e.loops.info
    let mut ids := []
    for h : pc in [:e.proc.code.size] do
      let ins := e.proc.code[pc]
      let .step op .. := ins | continue
      if exposes op then continue
      if (WordDemand.reads op).isNone then return []
      if let some d := WordNarrow.accumulator? ins then
        if (info.owner? pc).isSome then ids := d :: ids
    return ids

/-- A table bypasses the tested keys and literal writes. Keep any arm
    reached by another edge. Parallel and loop bodies can enter through
    additional gates, so they retain their original instruction streams. -/
private def Emitter.dispatchCode (e : Emitter) (code : List (Instr × Nat)) : List (Instr × Nat) := Id.run do
  if e.resultTables.get.isEmpty then return code
  let successors := fun pc => Id.run do
    let ins := e.proc.code[pc]!
    if let .step (.cmp .eq x y) _ _ := ins then
      if let some table := e.resultTable? pc then
        if (e.toProcedure.wordDecision? pc .eq x y).isNone then
          return if table.total then [table.hit] else [table.hit,table.miss]
    return ins.successors
  let roots := 0 :: (e.bytePrefix.map (·.failure)).toList
  let .ok live := ControlFlow.visit successors (Array.replicate e.proc.code.size false) roots | return code
  return code.filter fun (_,pc) => live[pc]!

def Emitter.mergedCode (e : Emitter) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (frame : SelectedFrame e.proc e.storedWords)
    (storage := e.wordStorage) : Result WorkerCode := do
  let (_,base) :: alternatives := frame.targets | unreachable!
  let code := if e.debugInfo.isSome || !sites.isEmpty || !e.loops.info.regions.isEmpty then code
    else e.dispatchCode code
  let lower := ({e with lowWords := storage} : Emitter).bodyCode code sites plans frame.variant.mode
  let blocks ← lower base
  let mut body := blocks
  for (target,choice) in alternatives do
    if choice.chosenIds != base.chosenIds then
      body := (← lower choice).under (if target == .speed then Target.speed else "") body
  return body

end Vive.Core.Native
