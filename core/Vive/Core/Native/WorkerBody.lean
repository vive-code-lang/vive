import Vive.Core.BufferRepeat
import Vive.Core.Native.Debug
import Vive.Core.Native.LoopFma
import Vive.Core.Native.LoopMemory
import Vive.Core.Native.Tabulation
import Vive.Core.CLayout.Types
import Vive.Core.Native.Emitter
import Vive.Core.Parallel.Site
import Vive.Core.Native.Instructions
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.LinearByteFold
import Vive.Core.Native.LinkedChoice
import Vive.Core.Native.BoundWorker
import Vive.Core.Native.WorkerSelection
import Vive.Core.Native.LoopOrdered
import Vive.Core.Native.RepeatedLanes
import Vive.Core.Native.StructuredLoop
import Vive.Core.Native.LoopAffine
import Vive.Core.Native.Scan
import Vive.Core.Native.ChannelLoop
import Vive.Core.Native.Target
import Vive.C.Statement
import Vive.Core.Native.ForeignWorker
import Vive.Core.Native.Region.Emit
import Vive.Core.Native.Assembly
import Vive.Core.BytePrefix
import Vive.Core.Check.CallAccess
import Vive.Core.StoredWordPlan
import Vive.Core.StripLoop
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.SlotUse.DiscardedDivResults
import Vive.Core.Optimize.CounterCycles
import Vive.Core.CallBounds.Plan
import Vive.Core.CursorBounds
import Vive.Core.Optimize.Compaction.Close
import Vive.Core.Optimize.Compaction.Vacancy

/-! Render planned workers as C functions, including their loops and tables. -/
open Vive.C (Statement)

namespace Vive.Core
namespace Native

open Optimizer.Workers (SelectedFrame)

open Instructions

private def Emitter.stripStatement (e : Emitter) (index : String) : StripLoop.Statement → String
  | .set d a => e.place d ++ " = " ++ e.arg a ++ ";"
  | .bin f d a b => e.place d ++ " = " ++ binExpr e.layout.namePrefix f (e.arg a) (e.arg b) ++ ";"
  | .read d v layout => String.intercalate "\n" (["{"] ++
      readElement layout (e.place v ++ ".data + " ++ index) ++ [e.place d ++ " = value;", "}"])

private def Emitter.strip (e : Emitter) (loop : StripLoop.Loop e.proc) (fallback : Statement) : Statement :=
  let index := e.place loop.counter
  let stride := e.arg (.lit loop.stride)
  let guards := ["first <= last", "last <= UINT64_MAX - " ++ stride] ++ loop.views.map fun v =>
    let len := e.place v ++ ".len"
    len ++ " >= " ++ stride ++ " && last <= " ++ len ++ " - " ++ stride
  let operations := String.intercalate "\n" (loop.body.map (e.stripStatement index))
  let fast := Statement.join "\n" ["{",
    "const uint64_t first = " ++ index ++ ", last = " ++ e.place loop.limit ++ ";",
    "if (" ++ String.intercalate " && " guards ++ ") {",
    "const uint64_t trips = (last - first) / " ++ stride ++ " + 1;",
    "for (uint64_t j = 0; j < trips; ++j) {", index ++ " = first + j * " ++ stride ++ ";",
    operations, "}", index ++ " = first + trips * " ++ stride ++ ";",
    go loop.finish, "}", "}", .mark (label loop.header ++ "_scalar")]
  fast ++ "\n" ++ fallback

private def Emitter.countShifts (e : Emitter) (loop : ShiftRuns.Loop p head) : Statement :=
  let word := e.place loop.word
  let acc := e.place loop.accumulator
  let step := e.arg (.lit loop.increment)
  let count := "(UINT64_C(64) - vv_clz64(" ++ word ++ "))"
  "if (" ++ word ++ " != 0) { " ++ acc ++ " += " ++ count ++ " * " ++ step ++ "; " ++
    word ++ " = 0; } " ++ go loop.finish

/-- A certified sequential scan can use a snapshot move only in the matching
    direction and only when every source and destination access will succeed.
    Other cases execute the original CFG, including its partial refusal state. -/
private def Emitter.byteMove (e : Emitter) (scan : ByteMoveRuns.Loop p head) (scalar : Statement) : Statement := Id.run do
  let view := e.place scan.data
  let src := e.place scan.src
  let dst := e.place scan.dst
  let left := e.place scan.left
  let value := e.place scan.value
  let (guards, firstSrc, firstDst, lastRead, change) := match scan.direction with
    | .forward =>
      ([s!"{dst} <= {src}", s!"{src} <= {view}.len", s!"{left} <= {view}.len - {src}"],
        src, dst, s!"{src} + {left} - 1", "+=")
    | .backward =>
      ([s!"{src} <= {dst}", s!"{dst} <= {view}.len", s!"{left} <= {src}"],
        s!"({src} - {left})", s!"({dst} - {left})", s!"{src} - {left}", "-=")
  let checks := String.intercalate " && " (s!"{left} != 0" :: guards)
  let work : List Statement := [s!"{value} = {view}.data[{lastRead}];",
    s!"memmove({view}.data + {firstDst}, {view}.data + {firstSrc}, (size_t){left});",
    s!"{src} {change} {left};", s!"{dst} {change} {left};", s!"{left} = 0;", go scan.finish]
  return "if (" ++ checks ++ ") { " ++ Statement.join " " work ++ " } " ++ scalar

/-- Rotate the carrier through a complete interval. Its last resident goes
    back into the carrier while the overlapping move advances the prefix. -/
private def Emitter.exchangeRun (e : Emitter) (run : ExchangeRuns.Loop p head) : Statement := Id.run do
  let storage := e.place run.store
  let some (len,ty) := (match (e.slots[run.store]!).ty with
    | .buf t => some (storage ++ ".len",t)
    | .array n t => some (toString n,t)
    | _ => none) | return ""
  let pos := e.place run.cursor
  let limit := e.arg run.limit
  let item := e.place run.item
  let tyName := e.layout.ctype ty
  let first := e.layout.typedCell ty storage pos
  let copy := e.layout.transfer ty
  let finish : Statement := s!"{pos} = {limit}; " ++ go run.finish
  let work : List Statement := [
    s!"{tyName} *p = &({first});",
    s!"const size_t n = {limit} - {pos} - 1;",
    s!"{tyName} carry;",
    "if (!n) {",
    copy "carry" "*p", copy "*p" item, copy item "carry", finish, "}",
    "const size_t width = sizeof(*p) < sizeof(size_t) ? sizeof(size_t) : sizeof(*p);",
    "const size_t cells = VV_SMALL_COPY_BYTES / width;",
    "if (n > cells) {",
    copy "carry" item, copy item "p[n]",
    "(memmove)(p+1, p, n * sizeof(*p));",
    copy "*p" "carry", finish, "}",
    copy "carry" "*p", copy "*p" item,
    "for (size_t j = 1; j <= cells; ++j) {",
    s!"{tyName} next;",
    copy "next" "p[j]", copy "p[j]" "carry",
    "if (j == n) {", copy item "next", "break; }",
    copy "carry" "next", "}",
    finish]
  return "if (" ++ pos ++ " >= " ++ limit ++ ") " ++ go run.finish ++
    " if (" ++ limit ++ " <= " ++ len ++ ") { " ++ Statement.join " " work ++ " }"

private def Emitter.ordinaryReturn (e : Emitter) (ok : Bool) : Statement :=
  let publish := e.placeResults.filterMap fun i => do
    let s := e.proc.decl.args[i]!
    guard (e.proc.decl.liveOnExit ok s)
    return e.layout.transfer s.ty ("(*" ++ e.formal i ++ ")") (e.place i)
  .text (String.intercalate " " (publish ++ [s!"return {ok};"]))

/-- The fast copy uses the same instruction renderer as its fallback. Its
    additional bounds facts hold only after the lowering plan's guard. -/
private def Emitter.versionBody (e : Emitter) (v : Optimizer.Version e.proc)
    (code : List (Instr × Nat)) (plans : List (List Nat)) (redirect : Nat → Statement → Statement) :
    Result (List Statement) := do
  let n := e.proc.code.size
  let (gate, pass, test) := match v.guard with
    | .iteration g =>
      let i := e.place g.index
      let tests := (i ++ " < " ++ e.arg g.limit) :: g.owners.map (fun s => i ++ " < " ++ e.place s ++ ".len")
      (n + v.header, n + v.region.first, String.intercalate " && " tests)
    | .entry g =>
      let limit := e.arg g.limit
      (2*n + v.header, n + v.header, e.place g.index ++ " <= " ++ limit ++ " && " ++ limit ++ " < " ++ e.place g.owner ++ ".len")
  let mut hot := [e.atPC v.header (Statement.mark (label gate) ++ " if (" ++ test ++ ") " ++ go pass ++ " " ++ go v.header)]
  for (ins,pc) in code do
    unless v.region.contains pc do continue
    let stmt ← match ins.retarget (v.region.target v.header n (gate != n+v.header) true pc) with
      | .step op yes no => emitOp e plans pc op yes no .ordinary (GuardedAccess.version? v pc)
      | .jump dst => pure (go dst)
      | .ret ok => pure (e.ordinaryReturn ok)
      | .fault => e.faultJump plans pc []
    hot := e.atPC pc (Statement.mark (label (n+pc)) ++ " " ++ redirect pc stmt) :: hot
  return hot.reverse

private def versionGate (v : Optimizer.Version p) (n : Nat) : Nat :=
  (match v.guard with | .iteration _ => n | .entry _ => 2*n) + v.header

structure WorkerCode where
  declarations : Statement
  first : Statement
  blocks : List Statement
  auxiliary : Statement

private def entryGate (pc : Nat) := label pc ++ "_entry"

def Emitter.bodyCode (e : Emitter) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (mode : Optimizer.Body)
    (choice : Loops.Selection e.proc e.storedWords) : Result WorkerCode := do
  let mut counted := #[]
  let mut versions := #[]
  let mut latches : Std.HashMap Nat (Loops.Implementation e.proc e.storedWords) := {}
  let mut gates : Std.HashMap String (String × (Option Nat → Bool)) := {}
  let mut spanSites : GuardedAccess.Sites e.proc e.elisions.descriptors := {}
  let floating := choice.chosen.any fun o => match o.implementation with
    | .lanes plan => plan.body.terms.any (·.changesFPStatus)
    | _ => false
  let during := (e.effects.summary e.proc.decl.name).during
  let share := floating && !(during.external || during.allocation || during.release)
  let mut declarations := if share then #[Statement.text "  const uint64_t worker_env = vv_ieee_group();"] else #[]
  let alternatives := Thunk.mk fun _ => LoopOrdered.alternatives choice
  let mut rowGates : Std.HashMap Nat Statement := {}
  for o in choice.chosen do
    if o.entersFrom none then gates := gates.insert (label o.entry) (entryGate o.entry,o.entersFrom)
    match o.implementation with
    | .lanes plan =>
      if let some series := e.loops.columns? e.effects choice plan then
        rowGates := rowGates.insert plan.header
          (RepeatedLanes.seededTile e plan series.update series.tile series.finish)
      let info := e.loops.info
      let parent := (info.atHeader? plan.header).bind fun r => r.parent.bind info.atHeader?
      if let some r := parent then
        unless choice.covered r.header do
          if let some m := plan.pitched? r.header then
            let body ← RepeatedLanes.pitched e plan m plans mode (choice.minimumTrips o.entry)
            rowGates := rowGates.insert m.header body
            gates := gates.insert (label m.header) (entryGate m.header,
              fun src => src.all fun pc => !r.contains pc)
    | .ordered (.shared r c) =>
      let flag := GuardedAccess.spanFlag r.header
      declarations := declarations.push (Statement.text s!"  bool {flag} = false;")
      if holds : c.supported e.elisions.descriptors then
        for access in c.spans.attach do spanSites := GuardedAccess.shared spanSites c holds access
    | .version v =>
      versions := versions.push v
      gates := gates.insert (label v.header) (label (versionGate v e.proc.code.size),
        fun source => source.all (fun pc => pc != v.header && !v.region.contains pc))
    | .lap (.fitted l) =>
      counted := counted.push l
      latches := latches.insert l.latch o.implementation
    | .strip l => latches := latches.insert l.latch o.implementation
    | .copy l => latches := latches.insert l.loop.postTest o.implementation
    | .finiteFma row => latches := latches.insert row.back o.implementation
    | _ => pure ()
  let enter := fun source name => match gates[name]? with
    | some (gate, eligible) => if eligible source then gate else name
    | none => name
  let redirect := fun pc (text : Statement) =>
    if gates.isEmpty then text else text.mapJumps (enter (some pc))
  let nests := if e.loopLowering && sites.isEmpty then
    e.loops.fixedNests.filter fun (head,back) => !choice.covered head && !choice.covered back
    else #[]
  let opens := Std.HashSet.ofList (nests.toList.map Prod.fst)
  let closes := Std.HashSet.ofList (nests.toList.map Prod.snd)
  -- Choose the scalar or optimized statement for this PC. A fused
  -- load group also records the first PC outside its covered range.
  let block := fun (ins : Instr) (i next : Nat) => do
    let mut next := next
    let implementation := choice.implementationAt? i
    let latch := latches[i]?
    let stmt : Statement ← match ins with
      | .ret ok => pure (e.ordinaryReturn ok)
      | .fault => e.faultJump plans i []
      | .jump pc =>
        if latch matches some (.strip _) then
          pure (.jump (label pc ++ "_scalar"))
        else pure (go pc)
      | .step op yes no =>
        match implementation with
        | some (.counterCycle (.advance key)) =>
          let index := e.place key.index
          let limit := e.arg key.limit
          pure (Statement.text s!"if ({index} < {limit}) {index} = {limit}; " ++ go key.finish)
        | some (.counterCycle (.jump target)) => pure (go target)
        | _ => emitOp e plans i op yes no mode spanSites[i]?
    let stmt := match latch with
      | some (.copy site) => Statement.target Target.speed (stmt.retarget (label site.head) (label site.head ++ "_copy_scalar")) stmt
      | _ => stmt
    let mut scalar := match implementation with
      | some (.strip loop) => e.strip loop stmt
      | some (.linearFold loop) => e.linearByteFold loop ++ "\n" ++ stmt
      | some (.copy site) => e.boundedCopy site stmt
      | some (.repeatStore loop) => e.repeatedStore loop stmt
      | some (.countShifts loop) => e.countShifts loop
      | some (.move loop) => e.byteMove loop stmt
      | _ => stmt
    if i ≥ next then
      if let .step (.load _ source (.lit _)) _ failure := ins then
        if let some group := LoadRuns.atPC? e.proc source i failure then
          scalar ← e.fastLoads group scalar
          next := i + group.reads.length
    let text ← match implementation with
      | some (.lap (.structured l)) => e.structuredLap plans mode l
      | _ => pure scalar
    let text := match latch with
      | some (.lap (.fitted l)) => text.retarget (label l.head) (countedScalar l.head)
      | some (.finiteFma row) => text.retarget (label row.head) (label row.head ++ "_scalar")
      | _ => text
    let text := match implementation with
      | some (.lap (.fitted l)) => e.countedGate l text
      | some (.finiteFma row) => e.finiteLoop row text
      | _ => text
    let text := match ins with
      | .jump dst => match choice.implementationAt? dst with
        | some (.record _ plan) => if plan.back == i then text.retarget (label dst) (recordScalar dst) else text
        | _ => text
      | _ => text
    let text := match implementation with
      | some (.record words plan) =>
        Statement.text (e.recordGate words plan) ++ .mark (recordScalar i) ++ " " ++ text
      | some (.scan scan) => Scan.render e i scan text
      | _ => text
    let text := if closes.contains i then Statement.text "continue; }"
      else if opens.contains i then
        Statement.text (";\n#if defined(__clang__) && " ++ Target.speed ++
          "\n#pragma clang loop unroll(enable)\n#endif\nfor (;;) {\n") ++ text
      else text
    let original := Statement.mark (label i) ++ " " ++ text
    let gate := Statement.mark (entryGate i) ++ " "
    let text ← match implementation with
      | some (.ordered plan) => do
        pure (gate ++ (← LoopOrdered.render e plans mode plan (choice.minimumTrips i)) ++ "\n" ++ original)
      | some (.lanes plan) => do
        let repeated ← RepeatedLanes.render e plan plans mode (choice.minimumTrips i)
        let worker ← match LoopOrdered.planes? e plans mode choice alternatives plan with
          | some full => full
          | none => pure (Statement.text (LoopLanes.render e plan (choice.minimumTrips i) share))
        pure (gate ++ rowGates.getD i (.text "") ++ repeated ++ worker ++ "\n" ++ original)
      | some (.exchange loop) =>
        pure (gate ++ e.exchangeRun loop ++ "\n" ++ original)
      | some (.callLanes cases) => do
        let fallback ← LoopOrdered.displaced e plans mode choice alternatives i
        let selected := LoopLanes.renderChoices e cases (choice.minimumTrips i) fallback
        pure (gate ++ selected ++ "\n" ++ original)
      | some (.splitLanes split) =>
        pure (gate ++ Statement.text (LoopLanes.renderSplit e split (choice.minimumTrips i)) ++ "\n" ++ original)
      | some (.channels plan) => do
        pure (gate ++ ChannelLoop.render e plan ++ "\n" ++ original)
      | some (.affine plan) => do
        pure (gate ++ (← affineLoop e plan original plans))
      | some (.lap (.peeled trip)) => do
        pure (gate ++ (← e.shortLap plans mode trip) ++ "\n" ++ original)
      | _ => match rowGates[i]? with
        | some rows => pure (gate ++ rows ++ original)
        | none => pure original
    return (redirect i text,next)
  let mut body := #[]
  let mut next := 0
  for (ins,i) in code do
    if sites.any (fun s => s.inside i) then continue
    let (text,cursor) ← block ins i next
    body := body.push (e.atPC i text)
    next := cursor
  let countedBodies ← counted.toList.mapM (e.countedBody plans mode redirect)
  let fast ← versions.toList.mapM (fun v => e.versionBody v code plans redirect)
  return ⟨Statement.join "\n" declarations.toList, .jump (enter none (label 0)), body.toList,
    Statement.join "\n" (fast.flatten ++ countedBodies)⟩

/-- Conditional code shares ordinary blocks, fallbacks and cleanup labels
    across target profiles. Label use is tracked through the alternatives. -/
def WorkerCode.under (test : String) (a b : WorkerCode) : WorkerCode :=
  let branch := fun x y => if x == y then x else Statement.target test x y
  ⟨branch a.declarations b.declarations, branch a.first b.first, a.blocks.zipWith branch b.blocks,
    branch a.auxiliary b.auxiliary⟩

/-- Reserve the named operands of calls, loans and IEEE scalar operations.
    Other bounded loop accumulators can use 32-bit locals. -/
def Emitter.wordStorage (e : Emitter) : Std.HashSet Nat :=
  if e.debugInfo.isSome || e.narrowWords.isEmpty || e.loops.info.regions.isEmpty ||
      e.proc.decl.nativeLeaf.isSome then e.lowWords else
    let ids := (accumulators e).filter e.narrowWords.contains
    if ids.isEmpty then e.lowWords else
      let reserved := e.proc.code.foldl reserve {}
      e.lowWords.insertMany (ids.filter fun i => !reserved.contains i)
where
  exposes : Op → Bool
    | .scalar _ expr => expr.floating
    | .call .. | .openWindow .. | .endLoans .. | .openSlice .. | .openSpan .. |
      .borrow .. | .borrowCell .. => true
    | _ => false
  reserve (ids : Std.HashSet Nat) : Instr → Std.HashSet Nat
    | .step op .. =>
      if exposes op then op.foldOperands ids (fun s _ i => s.insert i)
        (fun s arg => if let .reg i := arg then s.insert i else s) else ids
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
        if info.directOwners[pc]! < info.regions.size then ids := d :: ids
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

def Emitter.emitBody (e : Emitter) (tableWords : TableReader) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (plans : List (List Nat)) (frame : SelectedFrame e.proc e.storedWords)
    (declaration : String) (entry : List String := []) :
    Result String := do
  let storage := e.wordStorage
  let body ← e.mergedCode code sites plans frame storage
  let entry := entry.map Statement.text
  let entry := (e.finiteCaller.map e.finitePrelude).toList ++ entry
  let entry := match e.bytePrefix with
    | none => entry
    | some fields =>
      let test := match byteExtent? fields.fields.need with
        | some extent => "if (" ++ e.place fields.source ++ ".len < UINT64_C(" ++ toString extent ++ ")) "
        | none => ""
      entry ++ ["  " ++ test ++ go fields.failure]
  let exits ← e.faultExits plans
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) => do
    let i := e.argumentCount + j
    if let some (.literal b) := s.byteSource then some (e.byteLiteralDecl i b)
    else if s.byteSource.isSome then none
    else if e.borrowedRows.get.contains i then
      some ("  const " ++ e.layout.ctype s.ty ++ " *" ++ e.rowName i ++ ";")
    else if e.fieldHomes.contains i || e.discardedDivResults.contains i then none else
      let table := if s.ty == .slice .bytes then e.tableSize? i else none
      let ty := if let some size := table then ByteTable.localType size
        else if storage.contains i then "uint32_t" else e.layout.ctype s.ty
      some ("  " ++ ty ++ " " ++ e.place i ++ ";")
  let staged := e.placeResults.map fun i => "  " ++ e.layout.ctype e.proc.decl.args[i]!.ty ++ " " ++ e.place i ++ ";"
  let tables := code.filterMap fun (instr,pc) => match instr with
    | .step (.host (.table dst _ rows)) .. =>
      if (e.tableSize? dst).isSome then none else some s!"  vv_bytes {byteTableName pc}[{max 1 rows.length}];"
    | _ => none
  let prelude := (e.bound.parameters ++ (← e.tabulation tableWords) ++ staged ++ locals ++ tables ++ e.storagePrelude ++
    e.bound.locals).map Statement.text
  let present := fun (s : Statement) => match s with | .text "" => [] | _ => [s]
  let prelude := prelude ++ present body.declarations ++ entry ++ ["  " ++ body.first]
  return e.sourceFunction declaration prelude (body.blocks ++ present body.auxiliary) exits

-- Floating scalars are integer encodings. Inspect only initialized fields,
-- never padding, and let the checked worker handle other representations.
private partial def zeroProduct? (l : Layout) (g : Checked) (t : Ty) (field : String) : Option String := do
  if t.isScalar then return field ++ " == 0"
  let .named name args := t | none
  let r ← g.records.find? (·.name == name)
  guard (!r.isHostOwned && !r.isHostView && r.cases.isEmpty && r.vtable.isEmpty)
  let fields ← (r.fieldsAt args).zipIdx.mapM fun (f,i) =>
    zeroProduct? l g f.ty (field ++ "." ++ l.field t i)
  guard (!fields.isEmpty)
  return String.intercalate " && " fields

private def Emitter.zeroRepeat? (e : Emitter) : Option String := do
  let elem ← BufferRepeat.element? e.proc.decl
  guard (!e.banked && !e.layout.layoutAllocator elem && !e.debugInfo.any (·.stepping))
  let zero ← zeroProduct? e.layout e.graph elem (e.place 2)
  return "  if (" ++ zero ++ ") return vv_buffer_zeroed(&" ++ e.place 0 ++ ", " ++
    e.place 1 ++ e.layout.storeArgs elem ++ ");"

def WorkerPlan.emitWorker (w : WorkerPlan) (read : LinearByteFold.ReadTable)
    (prototype : String) (code : List (Instr × Nat))
    (sites : List Parallel.Site) (region : Option Region.Emission) : Result String := do
  let e := w.toEmitter
  let plans ← e.cleanups code
  let call := fun (suffix : String) (values : List Nat) =>
    let args := (List.range e.argumentCount).map fun i =>
      (if values.contains i && !e.valueInputs.contains i then "*" else "") ++ e.formal i
    e.toModule.symbol e.proc.decl.name ++ suffix ++ "(" ++ String.intercalate ", " ((if e.banked then ["banks"] else []) ++ args) ++ ")"
  let dispatch := if w.bodies.any (fun f => f.variant == .range) then
      let gate := String.intercalate " && " <| e.ranges.guards.map fun (owner,n) =>
        e.place n ++ " <= " ++ e.place owner ++ ".len"
      ["  if (" ++ gate ++ ") return " ++ call "_range" [] ++ ";"]
    else []
  let mut definitions := (region.map fun r => e.sourceHelper r.definitions).toArray
  for body in w.bodies do
    let frame := variantFrame body.variant e
    let signature := match body.variant with
      | .ordinary => prototype
      | .range =>
        -- Native vectorization of an ordered loop uses the dispatcher's target.
        let root := if body.uses .ordered then some ⟨e.proc.decl.name,InlinePolicy.clones⟩ else none
        w.prototype .range "_range" (inlineRoot := root)
      | .checked => w.prototype .checked "_checked" true
      | .full => w.prototype .full "_full"
      | .finite => w.prototype .finite "_finite"
    let entry := frame.zeroRepeat?.toList ++ region.toList.flatMap (fun r => r.dispatch frame) ++
      (if body.variant == .ordinary then dispatch else [])
    let text ← frame.emitBody read code sites plans body signature entry
    definitions := definitions.push (if body.variant == .finite then
        "#if " ++ finiteFmaTarget ++ "\n" ++ text ++ "\n#endif"
      else text)
    if body.variant == .checked then
      let wrapper := [prototype ++ " {"] ++ dispatch ++
        ["  return " ++ call "_checked" (e.checkedInputs.getD []) ++ ";", "}"]
      definitions := definitions.push (e.sourceHelper (String.intercalate "\n" wrapper))
  return String.intercalate "\n\n" definitions.toList

/-- The callback settles its row and all extra arguments on a fault.
    Reconstruct just the owner's hole, then use its normal disposer. -/
private def Layout.residentUnwind (l : Layout) (store : Ty) (root index : String) : Option String :=
  match store with
  | .array count elem =>
    -- The checked prefix holds the last element in the selected slot.
    -- The direct call left it at the end, so visit it at the same turn.
    let last := count - 1
    let pos := s!"j == {index} ? {last} : j"
    let drop := l.drop elem (l.typedCell elem root pos)
    some (s!"for (size_t j = {last}; j-- > 0;) " ++ "{ " ++ drop ++ " }")
  | .cell elem => some (l.cellFree elem (root ++ ".data"))
  | .slots elem =>
    some (l.slotFunction elem "vacate" ++ s!"(&{root}, {index}); " ++ l.drop store root)
  | .buf elem =>
    some ("vv_compact rest = {" ++ root ++ ", " ++ index ++ ", (" ++ index ++ ") + 1}; " ++
      l.drop (.compact elem) "rest")
  | _ => none

/-- The owner is parked while its selected row is lent out. Both ordinary
    exits retain the row. Only a fault requires settling the rest of the owner. -/
def Emitter.residentBody? (e : Emitter) (prototype : String) :
    Result (Option String) := do
  if e.banked then return none
  let some edit := e.graph.residentEdits.lookup e.proc.decl.name | return none
  let store ← e.typeAt edit.root
  let root := e.place edit.root
  let index := e.place edit.index
  let (invalid,offset,elem) ← match store, edit.window with
    | .array count elem, none =>
      pure (index ++ " >= " ++ toString count, index, elem)
    | .cell elem, none => pure (index ++ " != 0", "0", elem)
    | .slots elem, none =>
      pure ("!" ++ e.layout.slotFunction elem "has" ++ "(&" ++ root ++ ", " ++ index ++ ")", index, elem)
    | .buf elem, none =>
      pure (index ++ " >= " ++ root ++ ".len", index, elem)
    | .buf elem, some (start,size) =>
      let first := e.place start
      let count := e.place size
      pure (first ++ " > " ++ root ++ ".len || " ++ count ++
        " > " ++ root ++ ".len - " ++ first ++ " || " ++ index ++ " >= " ++ count,
        first ++ " + " ++ index, elem)
    | _, _ => throw "invalid resident edit owner"
  let values := e.inputs[edit.target]?.getD []
  let actual := fun pos value => (if values.contains pos then "" else "&") ++ value
  let cell := e.layout.typedCell elem root offset
  let arguments := actual 0 cell :: edit.stateArgs.zipIdx.map (fun (i,j) => actual (j+1) (e.place i))
  let (suffix,arguments) := if e.bound.forwarding?.isSome then ("_bound","bound" :: arguments) else ("",arguments)
  let call := e.toModule.symbol edit.target ++ suffix ++ "(" ++ String.intercalate ", " arguments ++ ")"
  let kept := e.proc.decl.exitNames false
  let cleanup := edit.stateArgs.reverse.filterMap fun i =>
    let s := e.slots[i]!
    if s.live && !kept.contains s.name then some (e.layout.drop s.ty (e.place i)) else none
  let refusal := if cleanup.isEmpty then "return false;" else
    "{ " ++ String.intercalate " " cleanup ++ " return false; }"
  let intro := prototype ++ " {\n  if (" ++ invalid ++ ") " ++ refusal ++ "\n  "
  -- The callee unwinds its arguments on a fault. A forgettable owner,
  -- such as an inline array of copyable values, has no cleanup left.
  if !e.faulty.contains e.proc.decl.name || e.slots[edit.root]!.canForget then
    return some (intro ++ "return " ++ call ++ ";\n}")
  let some unwind := e.layout.residentUnwind store root offset | return none
  return some (intro ++ "int status = " ++ call ++ ";\n  if (status < 0) { " ++ unwind ++ " }\n  return status;\n}")

private def Emitter.reserved? (e : Emitter) : Option String :=
  let name := e.proc.decl.name
  if e.frames.reserves name then
    some ("static inline " ++ e.signature "_reserved" true)
  else none

/-- Private banks are owned by this activation. The body borrows their
    addresses, so ordinary returns and fault returns use the same disposal. -/
private def Emitter.activation (e : Emitter) (prototype body : String) (count : Nat) : String :=
  let reserved := e.reserved?
  let args := List.range e.argumentCount
  let rows := args.map e.bank ++ (List.range count).map (fun i => s!"&locals[{i}]")
  let target := e.toModule.symbol e.proc.decl.name
  let params := args.map e.formal
  let call := target ++ "_body(" ++ String.intercalate ", " ("frame" :: params) ++ ")"
  let cleanup := e.frames.dispose e.proc.decl.name "locals" e.argumentCount count
  let init := if reserved.isSome then s!"  vive_init_private_at(locals, {count}, first);"
    else s!"  vive_init_private(locals, {count});"
  let lines := [
    s!"  struct vive_row locals[{count}]" ++ " = {0};", init,
    "  struct vive_row *frame[] = {" ++ String.intercalate ", " rows ++ "};",
    s!"  int status = {call};"] ++ cleanup ++ ["  return status;"]
  let activation := e.sourceHelper (C.function (reserved.getD prototype) (lines.map Statement.text))
  let ordinary := if reserved.isNone then [] else
    let actuals := String.intercalate ", " (s!"vive_reserve_private({count})" :: "banks" :: params)
    [e.sourceHelper (C.function prototype [.text s!"  return {target}_reserved({actuals});"])]
  body ++ "\n\n" ++ String.intercalate "\n\n" (activation :: ordinary)

def WorkerPlan.emit (w : WorkerPlan) (read : LinearByteFold.ReadTable)
    (prototype : String) (sites : List Parallel.Site) (direct : String → Bool := fun _ => false) :
    Result String := do
  let e := w.toEmitter
  if let some (.linked w) := e.proc.decl.nativeLeaf then
    let worker := workerLink w.toLinkedWorker e.fpEnvironment
    if direct e.proc.decl.name then
      if e.bound.forwarding?.isSome then return BoundWorker.invoke e worker prototype e.bound.fixed
      let link := directWorker worker e.layout e.proc.decl.args e.valueInputs true
      return "extern " ++ link.prototype ++ ";\n" ++ C.function prototype
        [.text ("  return " ++ link.symbol ++ "(" ++ String.intercalate ", " link.operands ++ ");")]
    let slots := List.range e.proc.decl.args.length
    let args := slots.map fun i => (if e.valueInputs.contains i then "(void *)&a" else "(void *)a") ++ toString i
    let args := (if worker.banks then "banks" else "NULL") :: args
    let (decl,target) := match e.layout.imports? with
      | some impl => ("", impl.symbol ++ ".call_" ++ worker.symbol)
      | none => (s!"struct vive_row;\nextern int {worker.symbol}({workerParams slots.length});\n",worker.symbol)
    return decl ++ C.function prototype [.text ("  return " ++ target ++ "(" ++ String.intercalate ", " args ++ ");")]
  if let some (.ambient op) := e.proc.decl.nativeLeaf then
    return ← ambientBody e.admittedFP op (e.toModule.symbol e.proc.decl.name) prototype
      (fun i => if e.valueInputs.contains i then s!"a{i}" else s!"(*a{i})")
  if let some (.assembly variants) := e.proc.decl.nativeLeaf then
    return e.assemblyBody prototype variants
  if let some (.region address extent) := e.proc.decl.nativeLeaf then
    return ← e.regionBody prototype address extent
  if let some symbol := e.proc.decl.foreignSymbol then
    return e.foreignBody prototype symbol e.graph.records
  if !e.debugInfo.any (·.stepping) then
    if let some body ← e.residentBody? prototype then return e.sourceHelper body
    if let some body := e.linkedChoice? prototype direct then return body
  let w := {w with discardedDivResults := SlotUse.discardedDivResults e.proc}
  let code ← e.proc.reachable
  let privateBanks := e.frames.privateBanks[e.proc.decl.name]?
  let region := w.arithmetic.plan?.map (Region.emit e)
  let body ← w.emitWorker read (if privateBanks.isSome then w.prototype .ordinary "_body" else prototype)
    code sites region
  return privateBanks.elim body (e.activation prototype body)

/-- A reader can survive edits to the entries. Its bounds check and address
    calculation depend on the shape, which is part of the link name. -/
structure TableShape where
  width : WordWidth
  count : Nat

def TableShape.ofTable (t : WordTable) : TableShape := ⟨t.width, t.words.size⟩

/-- Substitutions selected by the linker for this translation unit. -/
structure TableReads where
  literal? : String → Option TableShape := fun _ => none
  image? : String → Option RowImage := fun _ => none

private def TableShape.symbol (t : TableShape) (name : String) :=
  s!"vv_data_{t.width.bits}_{t.count}_{name}"

private def TableShape.declaration (t : TableShape) (name : String) :=
  HostABI.hidden s!"extern const uint{t.width.bits}_t {t.symbol name}[];"

def tableDefinition (name : String) (t : WordTable) :=
  let shape := TableShape.ofTable t
  shape.declaration name ++ "\n" ++ Instructions.tableDeclaration t.words t.width (some (shape.symbol name))

private def tableGetter (e : Emitter) (prototype symbol : String) (count : Nat) :=
  let index := e.place 0
  C.function prototype [
    .text s!"  if ({index} >= UINT64_C({count})) return false;",
    .text s!"  {index} = {symbol}[{index}];",
    .text "  return true;"]

def WorkerBody.render (plan : SelectedWorkers) (inlineRoot : Option InlineRoot)
    (scanDefinitions : List Scan.Kernel → Result (List String)) (wrappers : List String := [])
    (direct : String → Bool := fun _ => false) (inheritFrom : Option Module := none)
    (inlineWorkers : Std.HashSet String := {}) (tableReads : TableReads := {})
    (providers : List LinkedWorker := []) (frames : BoundWorker.Frames := {}) : Result (List String) := do
  let ⟨read,workers,fpEnvironment⟩ := plan
  let extra := inheritFrom.map fun m =>
    workers.filterMap fun w =>
      if m.symbol w.proc.decl.name == w.toModule.symbol w.proc.decl.name then none
      else some {w with localSymbols := m.localSymbols, fpEnvironment := true}
  let base := workerPrototypes workers inlineRoot inlineWorkers
  let bound := BoundWorker.select base direct providers frames
  let signatures := bound.entries ++ extra.elim [] (fun group => workerPrototypes group inlineRoot inlineWorkers)
  -- The host still admits the FP environment when all workers live in other units.
  let strict := fpEnvironment || workers.any fun w => match w.proc.decl.nativeLeaf with
    | some (.ambient op) => !op.driverInline
    | _ => false
  let driverInline := workers.any fun w => match w.proc.decl.nativeLeaf with
    | some (.ambient op) => op.driverInline
    | _ => false
  let declarations := signatures.flatMap fun (e, prototype) =>
    (prototype :: e.toEmitter.reserved?.toList).map (· ++ ";") ++ (if e.bodies.any (fun f => f.variant == .full) then [e.prototype .full "_full" ++ ";"] else []) ++
      (if e.finiteRow.isSome then ["#if " ++ finiteFmaTarget ++ "\n" ++ e.prototype .finite "_finite" ++ ";\n#endif"] else [])
  let mut locations : Std.HashMap String (String × Nat) := {}
  let mut literals := #[]
  let mut scans := []
  let mut packed := #[]
  for w in workers do
    let name := w.proc.decl.name
    if let some image := (w.rowImage? name).filter (!·.internal) then
      literals := literals.push (image.declaration name (image.ctype w.layout w.proc.decl))
    if w.libraryScans then
      if w.finiteCaller.isSome then scans := .finite :: scans
      for ins in w.proc.code do
        if let .step (.octetFind _ _ _ reverse) .. := ins then
          scans := (if reverse then .rfind else .find) :: scans
    let mut emitted : Std.HashSet Nat := {}
    for frame in w.bodies do
      for (_,selection) in frame.targets do
        for o in selection.chosen do
          match o.implementation with
          | .scan (.literal c) =>
            if w.debugInfo.isSome then continue
            let name := c.scan.accessor
            unless locations.contains name do
              let (symbol,count,data) := match tableReads.literal? name with
                | some t => (t.symbol name,t.count,t.declaration name)
                | none =>
                  let symbol := w.toModule.helperSymbols s!"literal_bytes_{literals.size}"
                  (symbol,c.table.words.size,"static " ++ Instructions.tableDeclaration c.table.words .u8 (some symbol))
              locations := locations.insert name (symbol,count)
              literals := literals.push data
          | .scan scan => if w.libraryScans then
              if let some k := Scan.kernel? scan then scans := k :: scans
          | .affine p =>
            if emitted.contains p.entry then continue
            let some copy := p.transposeCopy? | continue
            packed := packed.push (w.toEmitter.sourceHelper (w.toEmitter.packedTranspose p.entry copy) (some p.entry))
            emitted := emitted.insert p.entry
          | _ => pure ()
  let definitions ← signatures.mapM fun (e, prototype) => do
    let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
    let name := e.proc.decl.name
    let body ← if let some image := (tableReads.image? name).filter (·.complete) then
      let fast := e.toEmitter.tablePrefix (image.target e.toEmitter) (image.symbol name) image.count true
      pure (C.function prototype ((e.bound.parameters ++ [fast]).map Statement.text))
    else match tableReads.literal? name with
      | some shape =>
        let decl := if locations.contains name then "" else shape.declaration name ++ "\n"
        pure (decl ++ tableGetter e.toEmitter prototype (shape.symbol name) shape.count)
      | none =>
        let addresses := if e.debugInfo.isSome then e.literalBytes else fun n => locations[n]?
        let worker := {e with literalBytes := addresses}
        worker.emit read prototype sites direct
    let body := if e.proc.decl.nativeLeaf.isSome then e.toEmitter.sourceHelper body else body
    if strict then
      if let some (.ambient op) := e.proc.decl.nativeLeaf then
        if op.driverInline then return "VV_IEEE_NATIVE_BEGIN\n" ++ body ++ "\nVV_IEEE_NATIVE_END"
    if sites.isEmpty then return body
    let helpers ← sites.mapM fun s => do
      return e.toEmitter.sourceHelper (← e.toEmitter.joinTrampoline s) (some s.gate)
    return String.intercalate "\n\n" (helpers ++ [body])
  let kernels ← scanDefinitions scans.eraseDups
  let helpers := (workers.find? (·.uses .copy)).toList.map fun e => boundedCopyHelper e.copySymbol
  let packedDefs := if packed.isEmpty then [] else ["#if VV_HAS_BUILTIN(__builtin_shufflevector)"] ++ packed.toList ++ ["#endif"]
  let headers := (if strict || driverInline then ["#include \"ieee.h\""] else []) ++
    (if strict then ["VV_IEEE_STRICT_BEGIN"] else [])
  -- Matching FP modes let target-specific entries inline the same checked workers.
  let closing := if strict then ["VV_IEEE_STRICT_END"] else []
  return String.intercalate "\n" (headers ++ kernels ++ literals.toList ++ packedDefs ++ bound.declarations ++ declarations ++ helpers) ::
    definitions ++ bound.wrappers ++ wrappers ++ closing

end Native
end Vive.Core
