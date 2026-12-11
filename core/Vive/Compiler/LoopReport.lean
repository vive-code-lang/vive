-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.LoopProfile
import Vive.Compiler.Load
import Vive.Core.Foreign.Origins
import Vive.Core.Native.Callable
import Vive.Core.Native.LaneAccess
import Vive.Core.Native.LaneSchedule
import Vive.Core.Tabulate
import Vive.Core.Optimize.Loops.Report
import Vive.Core.Optimize.Loops.Affine.Lower
import Vive.Core.Native.WorkerSelection

namespace Vive.Compiler.LoopReport

open Core Core.Loops
open JsonOutput (encode object)

def usage := "vive loops FILE ROOT [--proc INSTANCE] [--target c] [--goal speed|size] [--json] [--trust-foreign-module FILE]"

structure Request where
  root : String
  instanceName : Option String := none
  goal : Goal := .speed
  json : Bool := false
  trusted : List String := []

def parse (r : Request) : List String → Option Request
  | [] => some r
  | "--proc" :: n :: more => parse {r with instanceName := some n} more
  | "--target" :: "c" :: more => parse r more
  | "--goal" :: goal :: more => Goal.parse? goal >>= fun g => parse {r with goal := g} more
  | "--json" :: more => parse {r with json := true} more
  | "--trust-foreign-module" :: path :: more => parse {r with trusted := path :: r.trusted} more
  | _ => none

private structure View where
  worker : Optimizer.Procedure
  profile : String
  selection : Selection worker.proc worker.storedWords
  admittedByteLoans : Bool
  arithmetic : Optimizer.ArithmeticRegion.Assessment
  intervalStores : List Ty := []

private def workerViews (plan : Native.SelectedWorkers) (goal : Goal) : List View :=
  plan.workers.flatMap fun w =>
    (w.loopSelections goal).map fun (profile,s) => ⟨w.toProcedure,profile,s,w.admittedByteLoans,w.arithmetic,w.layout.runStores⟩

private def views (program graph : Checked) (r : Request) (policy : PolicyFile) (options : Optimizer.Options) : Result (List View) := do
  checkForeignOrigins graph r.trusted
  let entry ← Native.prepareCallable graph r.root "vive_loop_entry" false false policy options
  let tables := PreparedTables.forExports program false
  let kernels := tables.mapSuccess LinearByteFold.Analysis.ofWords
  let plan := entry.lowering.planWorkers (tables.words entry.lowering.graph) kernels.find?
  return workerViews plan r.goal

private def describe (view : View) (o : Offer view.worker.proc view.worker.storedWords) : Report.Recipe := Id.run do
  let w := view.worker
  let slots := w.proc.decl.slots.toArray
  let slot := fun i => (slots[i]?).elim (toString i) (·.name)
  let arg := fun (a : Arg) => match a with | .reg i => slot i | .lit n => toString n
  let fixed := fun (values : List (Nat × UInt64)) => values.map fun (i,n) => s!"{slot i} = {n}"
  let extent := fun (s : Span) =>
    let unit := match (Optimizer.Access.atInstr w.proc.code[s.pc]!).map (·.kind) with
      | some .words => "word"
      | some .bytes => "byte"
      | _ => "element"
    let units := if s.width == 1 then unit else unit ++ "s"
    let base := if s.scale == 1 then arg s.base else s!"{s.scale} * {arg s.base}"
    let start := if s.offset == 0 then base else
      s!"{base} {if s.offset < 0 then "-" else "+"} {s.offset.natAbs}"
    s!"{slot s.view} covers {s.width} {units} per lap at ^{s.pc} (start {start}, stride {s.step})"
  let recipe := fun label guards => ({label,guards} : Report.Recipe)
  match o.implementation with
  | .linearFold f =>
    let exit := match f.exit with | .complete pc => s!"finish at ^{pc}" | .replay => "replay final scalar lap"
    return recipe s!"linear byte fold ({exit}, writes {slot f.index} and {slot f.state})" (some
      ([s!"{slot f.index} < {arg f.bound}", s!"{arg f.bound} <= extent({slot f.view})",
        s!"{slot f.state} <= UINT32_MAX"] ++
        (if f.maxStop < 0xffffffffffffffff then [s!"{arg f.bound} <= {f.maxStop}"] else []) ++
        (if f.exit matches .replay then [s!"{arg f.bound} - {slot f.index} > {LinearByteFold.width}"] else [])))
  | .record words r =>
    let exit := match r.action with | .validate .. => "validate terminal exits" | .replay .. => "replay observable row"
    return recipe s!"record validation ({exit}, writes {String.intercalate ", " (words.map slot)})"
      (some [s!"extent({slot r.view}) <= INT64_MAX",s!"row needs {r.extent} bytes, stride {r.stride}"])
  | .ordered ordered =>
    match ordered with
    | .shared _ c =>
      let guards := fixed c.guards ++ [s!"nonempty, nonwrapping trip at ^{c.trip.test} and all {c.spans.size} spans fit every lap"]
      return { (recipe "shared-body span preflight" (some guards)) with preflight := some (c.trip.test,c.spans) }
    | .motion _ motion =>
      let sites := String.intercalate ", " (motion.items.toList.map fun item => s!"^{item.pc}")
      return recipe s!"ordered invariant motion at {sites}" (some [])
    | .objects _ c _ =>
      let (start,target) := match c.destination with
        | .indexed v counter _ => (slot counter,slot v)
        | .append b _ => (s!"len({slot b})",s!"capacity({slot b})")
      let range := s!"[{start}, {arg c.limit})"
      let fits := fun (extent : String) => match c.destination with
        | .indexed .. => s!"{range} fits {extent}"
        | .append .. => s!"prefix of {range} within {extent}"
      match c.input with
      | .copy source => return recipe "typed range copy" (some
          [fits s!"{slot source} and {target}", s!"disjoint ranges of {c.shape.layout.size}-byte elements"])
      | .fill item =>
        let value := match c.destination with
          | .indexed .. => [s!"{arg item} has a known repeated-byte representation"]
          | .append .. => []
        return recipe "typed range fill" (some (fits target :: value))
    | .elements _ m =>
      let mut guards := [s!"{slot m.read} = 0 and {slot m.written} = 0",
        s!"{slot m.length} = extent({slot m.source}) and is divisible by {m.input.bytes}",
        s!"{slot m.destination} fits {m.output.bytes} bytes per input element"]
      if let some (.word,i) := m.capture then
        if !m.valueFit && m.captureFit && m.overflow.isSome && m.output.bytes < 8 then
          guards := guards ++ [s!"{slot i} fits the output word"]
        if m.selectedByte && m.output == .u8 then
          guards := guards ++ [s!"selected-byte arm requires {slot i} divisible by 8 and below {8*m.input.bytes}"]
        if m.zeroIdentity then guards := guards ++ [s!"identity arm requires {slot i} = 0"]
      let apart := view.admittedByteLoans && ByteRanges.separateArgs w.proc.decl m.source m.destination
      if (m.identity || m.zeroIdentity) && m.source != m.destination && !apart then
        guards := guards ++ [s!"identity copy requires disjoint windows for {slot m.source} and {slot m.destination}"]
      return recipe (if m.identity || m.zeroIdentity then "element-counted map with identity arm" else "element-counted map") (some guards)
    | .counted _ variants =>
      let guards := variants.toList.zipIdx.flatMap fun (v,i) =>
        let storage := v.bulk.toList.flatMap fun b => match b.destination,b.transfer with
          | .append dst, .copy src =>
            [s!"{slot dst} has capacity for the fitted prefix",
             if b.disjoint then s!"{slot dst} has a separate backing from {slot src.view}"
             else s!"disjoint source and append windows for {slot src.view} and {slot dst}"]
          | .append dst, .fill _ => [s!"{slot dst} has capacity for the fitted prefix"]
          | .view _, _ => []
        let checks := v.arithmetic.tests.size + v.arithmetic.facts.size
        let width := if checks == 0 then [] else
          let suffix := if v.arithmetic.bounded then s!" for at most {v.arithmetic.maxLaps} laps" else ""
          let unit := if checks == 1 then "check" else "checks"
          [s!"omits {checks} word overflow {unit}{suffix}"]
        let operands := v.fields.inputs.map fun j => s!"{slot j} <= {v.fields.high}"
        let probes := v.fields.probes.toList.map fun (pc,probe) =>
          s!"{probe.fields.size} fields of {slot probe.root} <= {probe.high} or resume at ^{pc}"
        (width ++ operands ++ probes ++ (fixed v.guards) ++ [s!"nonwrapping trip at ^{v.trip.test}"] ++
          (v.fit.windows.toList.map fun c => s!"extent({slot c.view}) covers {c.fixed} + {c.rate} * {arg v.trip.limit}") ++
          v.spans.toList.map extent ++ storage).map fun g => s!"variant {i}: {g}"
      let label := match variants.toList with
        | [v] => match v.bulk with
          | some b => match b.destination,b.transfer with
            | .append _, _ => "bulk buffer append"
            | .view _, .copy _ => "bulk copy"
            | .view _, .fill _ => "bulk fill"
          | none => "element-counted scalar loop"
        | _ => "element-counted scalar loop"
      return recipe label (some guards)
  | .callLanes choices =>
    let tags := choices.variants.toList.map (fun row => toString row.1)
    return recipe "stored prefix selected by a helper input" (some [
      s!"{slot choices.selector} is one of {String.intercalate ", " tags}",
      "other inputs use their ordinary schedule"])
  | .splitLanes s =>
    let spans := fun (arm : Lanes.Plan view.worker.proc) => (arm.physicalSpans view.admittedByteLoans).map fun s =>
      s!"{slot s.view}[{s.indexExpr arg (some "lane")}, {s.layout.bytes} byte(s)]"
    let branches := s.branches.map fun (test,arm) =>
      let cond := Core.Native.LoopLanes.condition arg test
      s!"{cond} selects {String.intercalate ", " (spans arm)}"
    return recipe "invariant selection of fitted maps" (some (branches ++ [
      s!"otherwise {String.intercalate ", " (spans s.fallback)}",
      "the selected map fits its own prefix before scalar replay"]))
  | .lanes v =>
    let window := fun (s : Lanes.Span) => s!"{slot s.view}[{s.indexExpr arg (some "lane")}, {s.layout.bytes} byte(s)]"
    if let some t := v.bulkTransfer? (v.fieldMove? view.admittedByteLoans) then
      return recipe "ordered fitted transfer" (some [
        s!"{window t.source} and {window t.destination} cover the prefix",
        "the final lap runs in source order with the live backing and scalar outputs"])
    let fitted := v.fittedMap || v.fittedReduction
    let groups := Thunk.mk fun _ => Native.LoopLanes.grouping v slots
    let minimum := Native.LoopLanes.minimumCount v groups (if fitted then 1 else o.cost.lanes)
    let minimum := v.maskWidth?.getD minimum
    let minimum := match v.storedPrefix with
      | none => minimum
      | some .ordered => 1
      | some (.packed scan) =>
        let (lanes,tiles) := Native.PrefixLanes.grouping v scan
        lanes * tiles
    let mut guards := [if fitted && minimum == 1 then "nonempty fitted prefix" else s!"at least {minimum} complete lanes"] ++
      (v.physicalSpans view.admittedByteLoans).map (fun span => s!"{window span} covers the prefix")
    if !v.tables.isEmpty then
      if let some n := groups.get.period then
        guards := guards ++ [s!"complete groups of {n} lanes before the checked tail"]
    let laneOutputs := Report.LaneOutput.ofPlan v view.admittedByteLoans
    guards := guards ++ v.tables.flatMap fun (table,count) =>
      let unit := if slots[table]!.ty.sliceElement?.isSome then "elements" else "bytes"
      s!"extent({slot table}) covers {count} table {unit}" ::
      (v.tableConflicts view.admittedByteLoans table).map fun dst =>
        s!"table {slot table} and {slot dst} are disjoint"
    for output in laneOutputs do guards := guards ++ output.guards slot
    if let some .ordered := v.storedPrefix then
      return {label := "ordered shift prefix", guards := some guards, laneOutputs}
    if let some (.packed scan) := v.storedPrefix then
      if !(scan.output matches .extrema ..) then
        let (n,_) := Native.PrefixLanes.grouping v scan
        let tests := (v.withBatch n).cSeparationTests "lane_count" slot arg view.admittedByteLoans
        let bits := 8 * scan.src.layout.bytes
        let cell := if bits == 8 then "byte" else scan.src.layout.spelling
        let host := if bits == 8 then "" else " on a little-endian target"
        let (family,inputs) := match scan.output with
          | .modular (.biased _) .. => ("ordered",[s!"the incoming key and its bias fit u{bits}"])
          | .modular (.predicate _) .. => ("predicate",["the incoming state is boolean or the ordinal initializes it"])
          | .modular (.constant _) .. => ("constant operand",[])
          | .modular .. => ("modular",[])
          | _ =>
            let seed := if scan.op == Lanes.Combine.band then [] else [s!"the incoming key fits u{bits}"]
            ("bitwise",seed ++ [s!"the invariant XOR mask fits u{bits}"])
        return {label := s!"{family} {cell} prefix", guards := some (guards ++ tests ++ inputs ++
          ["native vector shuffles are available" ++ host]), laneOutputs}
      let label := if scan.op == .greatest then "prefix maximum" else "prefix minimum"
      guards := guards ++ ["the incoming key and invariant operands fit u32",
        "native vector shuffles are available on a little-endian target"]
      if (v.disjoint? view.admittedByteLoans scan.src.view scan.dst.view).isNone then
        guards := guards ++ [s!"{slot scan.src.view} and {slot scan.dst.view} are disjoint"]
      return {label, guards := some guards, laneOutputs}
    if v.body.ambient then
      guards := guards ++ ["the caller's floating controls allow grouped arithmetic"]
      let ranges := (v.body.terms.toList.filter (v.checkConversion ·)).filterMap fun
        | .fromInt32 _ true _ => some "sign-extended i32 inputs"
        | .fromInt32 _ false _ => some "zero-extended u32 inputs"
        | .trunc _ .i32 _ => some "i32 truncation inputs in [-2^31, 2^31)"
        | .trunc _ .u32 _ => some "nonnegative u32 truncation encodings below 2^32"
        | .trunc _ .i64 _ => some "i64 truncation inputs in [-2^63, 2^63)"
        | .trunc _ .u64 _ => some "nonnegative u64 truncation encodings below 2^63"
        | _ => none
      unless ranges.isEmpty do
        guards := guards ++ [s!"each lane requires {String.intercalate ", " ranges.eraseDups}, otherwise resume at ^{v.header} with the writes and floating status of the completed prefix"]
        if v.fittedMap && v.reductions.isEmpty then
          if let some proof := v.conversionPreflight? (v.usedTerms false) v.writebacks then
            guards := guards ++ [match proof.tests.size with
              | 0 => "operand bounds prove the conversions"
              | 1 => "one integer test can establish the conversion bounds before arithmetic"
              | n => s!"{n} integer tests can establish the conversion bounds before arithmetic"]
    if !fitted && !v.body.tests.isEmpty then
      guards := guards ++ [s!"all {v.body.tests.size} checked predicate(s) pass in every lane before committing, otherwise resume at ^{v.header}"]
    let label := if v.fittedMap then
        if v.hasFloat then "fitted floating-point map"
        else if v.spans.all (·.unitByte) then "ordered fitted byte map"
        else "fitted strided map"
      else if v.fittedReduction then "fitted reduction"
      else if v.reductions.isEmpty then "grouped lanes" else "grouped reduction"
    return {label, guards := some guards, laneOutputs}
  | .channels p =>
    return recipe s!"independent channels ({p.bits}-bit arithmetic, {p.carried.size} carried values)"
      (some ["whole fitted samples, identical or disjoint view windows, scalar continuation for remaining channels"])
  | .affine v =>
    let guards := v.guards ⟨slot,toString,fun v => s!"extent({slot v})",
      fun a b => s!"disjoint({slot a}, {slot b})"⟩
    let tiling := if v.kind == .tile then some v.blockSize else none
    let shuffleTile := v.transposeCopy?.isSome
    return {label := v.kindName, guards := some guards, dimensions := v.dimensions, tiling, shuffleTile}
  | .version v =>
    match v.guard with
    | .iteration g =>
      return recipe "per-lap bounds version" (some (s!"{slot g.index} < {arg g.limit}" ::
        g.owners.map fun owner => s!"{slot g.index} < extent({slot owner})"))
    | .entry g => return recipe "entry bounds version" (some [
        s!"{slot g.index} <= {arg g.limit}", s!"{arg g.limit} < extent({slot g.owner})"])
  | .lap (.fitted v) =>
    let bound := arg v.limit
    let remaining := s!"({bound} - {slot v.index})"
    let needs := v.needs.flatMap fun need => match need with
      | .series owner start width pitch rows =>
        [s!"{arg rows} nonempty windows in {slot owner} fit from {arg start}, width {arg width}, pitch {arg pitch}"]
      | .extent owner bytes => [s!"extent({slot owner}) >= {bytes}"]
      | .product owner width limit stride =>
        [s!"({arg limit} - 1) * {arg stride} + {width} <= extent({slot owner})"]
      | .cursor owner i stride => [s!"{slot i} <= extent({slot owner})",
          s!"{remaining} <= (extent({slot owner}) - {slot i}) / {stride}"]
    let rows := v.rows.toList.flatMap fun row => row.needs.map fun need =>
      let cap := match need.capacity with | .bytes i => s!"extent({slot i})" | .word a => arg a
      s!"{bound} <= {cap} / {need.stride}"
    return recipe "counted accesses" (some (s!"{slot v.index} < {bound}" :: needs ++ rows))
  | .strip v =>
    let last := slot v.limit
    return recipe "strided read loop" (some ([s!"{slot v.counter} <= {last}",s!"{last} <= wordMax - {v.stride}"] ++
      v.views.map fun owner => s!"extent({slot owner}) >= {v.stride} and {last} <= extent({slot owner}) - {v.stride}"))
  | .lap (.peeled v) =>
    return recipe "two-lap version" (some [s!"{slot v.index} < {arg v.limit}",s!"{arg v.limit} - {slot v.index} <= 2"])
  | .lap (.structured _) | .counterCycle _ => return recipe (Report.name o.kind) (some [])
  | _ => return recipe (Report.name o.kind) none

private def factLookup (w : Optimizer.Procedure) : Nat → Facts w.proc :=
  let table := Std.HashMap.ofList (w.loops.info.regions.toList.zip w.loops.facts.toList |>.map fun (r,f) => (r.header,f))
  fun header => table[header]!

private def accessFacts (w : Optimizer.Procedure) : JsonOutput.Value :=
  let sites := (w.loops.info.cyclicPCs.toList ++ w.loops.entryBounds.toList).eraseDups.mergeSort (· < ·)
  encode (sites.filterMap fun pc => do
    let a ← Optimizer.Access.atInstr w.proc.code[pc]!
    return object [("pc",encode pc), ("width",encode a.width), ("view",encode a.owner),
      ("entryWindow",encode (w.loops.entryBounds.contains pc)),
      ("ordinary",encode (w.inBounds pc .ordinary)), ("guarded",encode (w.inBounds pc .guarded)),
      ("full",encode (w.inBounds pc .full))])

private def arithmeticJSON (v : View) : JsonOutput.Value :=
  encode (v.arithmetic.report?.map fun reason => object [
    ("eligible",encode v.arithmetic.plan?.isSome), ("reason",encode reason),
    ("sites",encode (v.arithmetic.sites.map fun (pc,detail) => Report.siteJSON v.worker.proc pc detail))])

private def storageFacts (w : Optimizer.Procedure) : JsonOutput.Value :=
  encode (w.loops.storage.sites.map fun s =>
    object [("metadataInBounds",encode s.metadata), ("missingLivenessReason",encode s.cellReason),
      ("checkedCell",encode s.cell), ("nonzeroLink",encode s.linkedIndex), ("readAhead",encode s.readAhead),
      ("guard", object [("root",encode s.root), ("maskField",encode s.schema.mask),
        ("metadataField",encode s.schema.words), ("cellsField",encode s.schema.cells),
        ("condition",encode "mask < metadataExtent && cellCapacity <= metadataExtent - mask - 1")])])

private def envelope (r : Request) (status : String) (fields : List (String × JsonOutput.Value)) :=
  object ([("root",encode r.root), ("requestedInstance",encode r.instanceName),
           ("target",encode "c"), ("goal",encode (Report.name r.goal)),
           ("status",encode status)] ++ fields)

private def failure (r : Request) (status diagnostic : String) (details : List (String × JsonOutput.Value) := []) : IO UInt32 := do
  if r.json then IO.println (envelope r status (("diagnostic",encode diagnostic) :: details)).compress
  else IO.eprintln diagnostic
  return 1

private def profileJSON (v : View) (source : Option String) : JsonOutput.Value :=
  object [
    ("profile", encode v.profile), ("source",encode source),
    ("intervalStores",encode (v.intervalStores.map Ty.spelling)),
    ("ownerInitializers",encode ((v.worker.freshOwners.toList.mergeSort (fun a b => a.1 ≤ b.1)).map fun (pc,ranges) =>
      object [("pc",encode pc),("zeroRanges",encode (ranges.map fun (r : Nat × Nat) => [r.1,r.2]))])),
    ("callSpecialization", object ((v.worker.callContext.map fun c => [
      ("inputs",encode (c.arguments.map fun (i,n) => [i,n.toNat])),("sites",encode c.sites),
      ("originalWork",encode c.originalWork),("residualWork",encode c.residualWork)]).getD [])),
    ("arithmeticRegion",arithmeticJSON v),
    ("baseWordTests",encode (v.worker.loops.wordTests.toList.mergeSort (· < ·))),
    ("baseAccessFacts",accessFacts v.worker), ("storageFacts",storageFacts v.worker),
    ("affineAssessments",Report.affineJSON v.worker.loops.affineAssessments.get),
    ("plan", Report.json v.worker.proc v.worker.loops.info
      (factLookup v.worker) v.selection (describe v))]

/-- Inspect the selected frames of one lowered package unit. -/
def packageProfiles (plan : Native.SelectedWorkers) : List JsonOutput.Value :=
  ([.speed, .size] : List Goal).flatMap fun goal =>
    (workerViews plan goal).filterMap fun v =>
      if v.worker.loops.info.regions.isEmpty then none
      else some (profileJSON v (some v.worker.proc.decl.sourceName))

def runChecked (program : Checked) (r : Request) (options : Optimizer.Options := {})
    (write : String → IO Unit := IO.println) : IO UInt32 := do
  let trusted ← try r.trusted.mapM fun (file : String) => do
      if file.startsWith "asm:" || file.startsWith "region:" then return file
      System.FilePath.toString <$> IO.FS.realPath file
    catch e => return ← failure r "input-error" (toString e)
  let policy ← try loopPolicy catch e => return ← failure r "input-error" (toString e)
  let preparation : Result _ := do
    let (graph,renamed) ← program.reachableNamed r.root
    return (← views program graph {r with trusted} policy options, renamed)
  match preparation with
  | .error msg => failure r "export-error" msg
  | .ok (all,renamed) =>
    let instances := (all.map (·.worker.proc.decl.name)).eraseDups
    let origins := Std.HashMap.ofList (renamed.map Prod.swap)
    let originals := program.proceduresByName
    let contexts := Std.HashMap.ofList (all.filterMap fun v =>
      v.worker.callContext.map fun choice => (v.worker.proc.decl.name, choice))
    let source := fun symbol =>
      let origin := (contexts[symbol]?.map (·.source)).getD symbol
      origins[origin]? <|> originals[origin]?.map fun _ => (⟨origin,[]⟩ : ProcInstance)
    let sourceRows := instances.map fun n => object [("symbol",encode n),
      ("source",encode ((source n).map (·.name))),
      ("typeArguments",encode ((source n).map (fun i => i.types.map Ty.spelling)))]
    let details := [("preparedInstances",encode instances), ("sourceInstances",encode sourceRows)]
    let rows := all.filter fun v =>
      let symbol := v.worker.proc.decl.name
      r.instanceName.all fun wanted => wanted == symbol || (source symbol).any (fun i => wanted == i.name || wanted == i.spelling)
    if let some n := r.instanceName then
      if rows.isEmpty then
        let names := instances.map fun symbol => ((source symbol).map ProcInstance.spelling).getD symbol
        return ← failure r "missing-instance" s!"'{n}' is absent from export root '{r.root}'. Prepared instances: {String.intercalate ", " names}" details
    if r.json then
      let profiles := rows.map fun v => profileJSON v ((source v.worker.proc.decl.name).map ProcInstance.spelling)
      write (envelope r "ok" (("profiles",encode profiles) :: details)).compress
    else
      write s!"C export {r.root}, {Report.name r.goal}"
      for v in rows do
        let origin := ((source v.worker.proc.decl.name).map ProcInstance.spelling).getD v.worker.proc.decl.name
        write s!"[{v.profile}, {origin}] {Report.text v.worker.proc v.worker.loops.info (factLookup v.worker) v.selection (describe v)}"
        if let some reason := v.arithmetic.report? then
          let status := if v.arithmetic.plan?.isSome then "eligible" else "declined"
          let sites := v.arithmetic.sites
          let summary := if sites.any (·.2 == reason) then "" else ", " ++ reason
          write s!"  arithmetic region {status}{summary}"
          for (pc,detail) in sites do write ("    " ++ Report.siteText v.worker.proc pc detail)
        unless v.worker.loops.wordTests.isEmpty do
          let checks := v.worker.loops.wordTests.toList.mergeSort (· < ·)
          write ("  no overflow for any trip at " ++ String.intercalate ", " (checks.map fun pc => s!"^{pc}"))
        unless v.worker.loops.entryBounds.isEmpty do
          let sites := v.worker.loops.entryBounds.toList.mergeSort (· < ·)
          write ("  proved from entry windows at " ++ String.intercalate ", " (sites.map fun pc => s!"^{pc}"))
        for assessment in v.worker.loops.affineAssessments.get do write (Report.affineText assessment)
        for s in v.worker.loops.storage.sites do
          write s!"  storage guard on place {s.root}: mask < metadata extent and capacity <= extent - mask - 1"
          write s!"    proves ^{s.metadata} (metadata extent)"
          if s.readAhead then write s!"    reads the next directory word after a successful borrow at ^{s.cell}"
          write s!"    retains the cell check at ^{s.cell} because {s.cellReason}"
    return 0

def run (path : String) (r : Request) : IO UInt32 := do
  let program ← try load path catch e => return ← failure r "input-error" (toString e)
  runChecked program r

def command (args : List String) : IO UInt32 := do
  let path :: root :: options := args | IO.eprintln usage; return 2
  let some r := parse {root} options | IO.eprintln usage; return 2
  run path r

end Vive.Compiler.LoopReport
