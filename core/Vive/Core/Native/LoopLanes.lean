-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.PackedLanes
import Vive.Core.Native.PackedWord
import Vive.Core.Native.PrefixLanes
import Vive.Core.Native.SignedLanes
import Vive.Core.Native.Scalar
import Vive.Core.CByteIO
import Vive.C.Word

namespace Vive.Core.Native.LoopLanes
open Vive.C (Statement)

open Loops.Lanes

def condition (arg : Arg → String) (t : Loops.Lanes.Condition) : String :=
  let value : ConditionInput → String
    | .word x => arg x
    | .extent i => arg (.reg i) ++ ".len"
  C.compare t.cmp (value t.left) (value t.right)

private def combine (op : Combine) (a b : String) :=
  op.apply (fun bin => C.binary bin a b)
    s!"(({a}) < ({b}) ? ({a}) : ({b}))" s!"(({a}) < ({b}) ? ({b}) : ({a}))"

/-- Fixed groups stage their writes. A prechecked group can write a
    shorter range directly and still has fixed capacity for FP observations. -/
inductive Batch where
  | fitted (length : String)
  | fixed (length : Nat)
  | floating
  | checked (proof : ConversionPreflight)
  | guarded

def Batch.extent : Batch → String
  | .fitted n => n
  | .fixed n => toString n
  | .floating => "VV_IEEE_GROUP"
  | .checked _ => "lane_batch"
  | .guarded => "lane_count"

def Batch.capacity : Batch → String
  | .checked _ | .guarded => Batch.floating.extent
  | batch => batch.extent

inductive TableAccess
  | indirect
  | flat
  | grouped
  deriving BEq

structure Grouping where
  batch : Batch
  tests : Array Test
  effects : FloatingEffects
  period : Option Nat
  tables : TableAccess

def Grouping.direct (g : Grouping) := g.batch matches .fitted _

def Grouping.tableTail (g : Grouping) := g.tables == .grouped && g.period.isNone

def Grouping.replay (g : Grouping) (lanes := PackedTranspose.recordLanes) : Grouping :=
  let size := if lanes == PackedTranspose.recordLanes then Batch.floating else .fixed lanes
  { g with batch := if g.direct then .fitted size.extent else size }

def grouping (plan : Plan p) (slots : Array Slot) : Grouping :=
  let effects := plan.floatingEffects
  let compact := plan.compactionWidth?
  let total := plan.fittedMap || plan.fittedReduction
  let direct := total && compact.isNone && !effects.staged
  let gather := direct && plan.hasGather && plan.reductions.isEmpty && !plan.hasFloat
  let tests := plan.pendingTests
  let tables : TableAccess := Id.run do
    if plan.hasFloat then return .indirect
    let mut typed := false
    for (i,_) in plan.tables do
      let ty := slots[i]!.ty
      if ty matches .array .. | .buf .. then return .flat
      if !ty.isByteView then typed := true
    return if gather && typed && tests.isEmpty then .grouped else .indirect
  let period := (plan.packedWord?.bind PackedWord.period?) <|> plan.samplePeriod? <|> do
    guard (gather && tables == .indirect)
    return plan.groupWidth
  let batch := if direct then Batch.fitted "lane_count" else
    if effects.staged then .floating else .fixed (compact.getD plan.groupWidth)
  { effects, period, batch, tables, tests }

/-- Short inputs cannot enter a checked conversion or compaction group. -/
def minimumCount (plan : Plan p) (groups : Thunk Grouping) (minimum : Nat) :=
  let minimum := max minimum (plan.compactionWidth?.getD 0)
  if !plan.tables.isEmpty && groups.get.tableTail then 1
  else if plan.hasFloat && plan.fittedMap && groups.get.effects.mayRefuse then
    max minimum (PackedLanes.mapLanes plan) else minimum

/-- Keep a bit field at the width of the operation that consumes it.
    Stop at narrow arithmetic: its smaller lanes can be useful. -/
private def laneWidths (plan : Plan p) (fields : Array (Span × Value))
    (used : Array Bool) (folded : Array (Option String)) : Array Nat := Id.run do
  let terms := plan.body.terms
  if plan.hasGather then
    let mut widths := Array.replicate terms.size 8
    for term in terms do
      if let .gather _ _ (.term j) := term then widths := widths.set! j 64
    return widths
  let some (out,_) := fields[0]? | return #[]
  let bytes := out.layout.bytes
  unless [2,4,8].contains bytes && plan.body.reads.all (·.layout.bytes == bytes) &&
      fields.all (·.1.layout.bytes == bytes) do return #[]
  let bits := bytes * 8
  let demand := fun (widths : Array Nat) (v : Value) => Id.run do
    let .term i := v | return widths
    -- The folded operation already uses 32-bit operands.
    if folded[i]!.isSome then return widths.set! i (min bits 32)
    let .binary op .. := terms[i]! | return widths
    return if op matches .band | .bor | .xor | .shl | .shr then widths.set! i bits else widths
  let mut widths := Array.replicate terms.size 8
  let bounds := plan.wordBounds.get
  for j in [:terms.size] do
    let i := terms.size - 1 - j
    if used[i]! && (widths[i]! == bits || bits ≤ storageBits (StoredWord.decode bounds[i]!)) then
      widths := terms[i]!.operands.foldl demand widths
  return widths

private def vectorize := "#pragma clang loop vectorize(assume_safety)"

def independence (gnu : Bool) : Array String :=
  #["#ifdef __clang__",vectorize] ++
    (if gnu then #["#elif defined(__GNUC__)","#pragma GCC ivdep"] else #[]) ++ #["#endif"]

/-- Every store and input stream must be independent across laps to
    advertise vector safety. A full-word table map has no narrow
    stores to pack and no sample to reuse inside a group. Expose one
    lane at a time to the vectorizer while retaining the same prefix. -/
private def iteration (plan : Plan p) (count : String) (schedule : Grouping)
    (move : Option FieldMove) (wholeRows : Bool) : Array String := Id.run do
  let independent := schedule.direct && (plan.stridedMapCandidate || wholeRows) && !(move matches some (.descending _))
  let mut lines := if independent && !plan.hasGather then
    independence (wholeRows || (move matches some .paired)) else #[]
  -- Expand only the inner group of a proved row. The host can then
  -- combine its stores even in a cold arm of a profiled function.
  if plan.mapExtent matches .rows _ none then
    if let .fixed lanes := schedule.batch then
      lines := lines ++ #["#if defined(__GNUC__)", s!"#pragma GCC unroll {lanes}", "#endif"]
  let some period := schedule.period |
    return lines.push (s!"      for (uint64_t lane = 0; lane < {count}; ++lane)" ++ " {")
  let mut step := toString period
  if independent && plan.hasGather && plan.body.reads.all (·.divisor == 1) &&
      plan.body.stores.all (fun out => out.fields.all (fun f => f.1.layout.bytes == 8)) then
    step := "lane_step"
    lines := #["#ifdef __clang__", "    const uint64_t lane_step = 1;", vectorize,
      "#else", s!"    const uint64_t lane_step = {period};", "#endif"]
  return lines ++ #[s!"    for (uint64_t group = 0; group < {count}; group += {step})",
    s!"      for (uint64_t phase = 0; phase < {step}; ++phase)" ++ " {",
    "        const uint64_t lane = group + phase;"]

/-- A contiguous integer-to-float map with independent laps can finish
    complete groups before entering the checked scalar tail. Fixing the
    inner extent exposes the conversions to a low-cost auto-vectorizer. -/
private def castGroups (plan : Plan p) (admitted : Bool) : Bool := Id.run do
  unless plan.body.ambient && !plan.hasGather && plan.reductions.isEmpty do return false
  let some (dst,_) := plan.body.singleStore? | return false
  unless dst.contiguous && plan.body.reads.all (·.contiguous) do return false
  unless plan.body.terms.any (· matches .fromInt32 .binary32 ..) do return false
  return plan.independentLaps admitted

private def completeIteration (count : String) (body : Array String) (tableWidth? : Option Nat) : Array String :=
  -- Packed conversions already consumed full groups on some targets.
  -- Borrowed tables use the selected width and preserve load/store order.
  let cast := tableWidth?.isNone
  let width := tableWidth?.elim "VV_IEEE_GROUP" toString
  let hint := if cast then #["#if defined(__GNUC__)", "#pragma GCC ivdep", "#endif"] else #[]
  let groups := #[
    s!"      const uint64_t complete = {count} - {count} % {width};",
    s!"      for (uint64_t group = 0; group < complete; group += {width})"] ++ hint ++ #[
    s!"        for (unsigned i = 0; i < {width}; ++i)" ++ " {",
    "          const uint64_t lane = group + i;"] ++ body
  let groups := if cast then #["#ifndef VV_IEEE_LANES"] ++ groups ++
    #["#else", "      const uint64_t complete = 0;", "#endif"] else groups
  groups ++ #[s!"      for (uint64_t lane = complete; lane < {count}; ++lane)" ++ " {"] ++ body

/-- Run a fitted or staged group and publish the last lap's register values.
    The caller advances the cursors once the group has committed. -/
def group? (e : Emitter) (plan : Plan e.proc) (writes : Array (Nat × Value))
    (schedule : Grouping) (mask : Option (Nat × FlagFold) := none)
    (place : Nat → String := e.place)
    (paired : Bool := false) (move : Option FieldMove := none)
    (wholeRows := false) (captureOver? : Option Nat := none) (share := false) : Option (Array String) := Id.run do
  -- Keep the original branches unless the target preserves explicit
  -- selection of neutral operands before performing arithmetic.
  if plan.body.floatMode == .predicated then return none
  let arg := e.arg
  let mut lines := #[]
  let ⟨batch, tests, effects, _, tables⟩ := schedule
  let prechecked := batch matches .checked _
  let guarded := batch matches .guarded
  let count := batch.extent
  let fitted := schedule.direct
  let writeDirect := fitted || prechecked || guarded
  let validating := !tests.isEmpty
  let casts := effects.mayRefuse && !prechecked && !guarded
  let extent := fun view => s!"(uint64_t){place view}.len"
  let narrow := SignedLanes.ranges? plan
  let ⟨initial,source,captured⟩ :=
    PackedLanes.inputs plan place arg "lane_env" (share && !casts) (fitted && tables != .indirect)
  lines := lines ++ initial
  let mix := fun (x : String) => s!"VV_IEEE_MIX(lane_env, {x})"
  let facts := plan.castFacts
  let exprs : Syntax := {
    zeros := C.countZeros,
    word := arg, binary := fun op x y => C.binary op ("(uint64_t)(" ++ x ++ ")") ("(uint64_t)(" ++ y ++ ")") e.layout.namePrefix, compare := C.compare,
    choose := fun c x y => s!"{c} ? {x} : {y}",
    narrow := fun width x => s!"(uint{width}_t)({x})",
    magnitude? := fun bits x =>
      let sign := s!"(int64_t)(({x}) >> {bits - 1})"
      let signed := s!"(int{bits}_t)((int64_t)({x}) - ({sign} << {bits}))"
      some s!"({signed} < 0 ? -(int64_t){signed} : (int64_t){signed})",
    read := fun layout view i => if layout == .u8 then s!"(uint64_t){source view}[{i}]"
      else readValue layout s!"({source view} + {i})",
    fromInt32 := fun p signed x =>
      scalarExpression id id (.ofWord p (nativeWordOperand (if signed then .i32 else .u32) x)),
    truncWord := fun p k value x =>
      let arg := if casts then s!"{PackedLanes.validTrunc p k x} ? {x} : 0" else x
      let signed := if facts.kind p k value == .u64 then "" else "(int64_t)"
      s!"(uint64_t){signed}vv_ieee_{p.spelling}({arg})",
    scalar := fun op => scalarExpression id id op,
    extent, term := SignedLanes.word narrow }
  let floating := { exprs with
    word := captured
    term := fun i => if PackedLanes.needsMix plan (.term i) then mix (exprs.term i) else exprs.term i }
  -- Keep one lap's fields adjacent. The commit loop visits them in
  -- source order, so native compilers can combine neighboring stores.
  let mut fields := #[]
  let mut width := 0
  let outputs := plan.body.fields
  for field in outputs do
    fields := fields.push (field, width)
    width := width + field.1.layout.bytes
  if !writeDirect && !fields.isEmpty then
    -- Keep vector-sized transfers aligned on alternate stacks as well.
    lines := lines.push s!"      alignas({count} * {width} >= 64 ? 64 : 1) uint8_t lane_bytes[{count}][{width}];"
  if casts then lines := lines.push "      const vv_ieee_status status = vv_ieee_status_read();"
  -- Keep staged floating predicates at least as wide as packed operands.
  -- Narrower temporaries can force a smaller vector or a scalar loop.
  let minBits := if effects.staged then 32 else 8
  if validating || casts then lines := lines.push s!"      uint{minBits}_t lane_ok = 1;"
  for (i,_) in writes do lines := lines ++ #[s!"      uint64_t last{i} = 0;"]
  for r in plan.reductions do
    if let some (bits,.pack _) := mask then
      lines := lines.push s!"      uint8_t flags[{bits}];"
    else if mask.isNone then
      let bits := r.partialBits plan fitted
      let value := r.op.identity.toNat % 2^bits
      let init := if value == 0 then "0" else s!"UINT64_C({value})"
      lines := lines.push s!"      uint{bits}_t part{r.slot} = {init};"
  let cap := plan.operandCap e.storedWords
  let bounds := plan.wordBounds.get
  let choiceBounds := Thunk.mk fun _ => plan.operandBounds e.slots e.storedWords
  -- The current lap has changed neither memory nor floating status.
  -- Only advance past the preceding, fully published laps.
  let check := fun valid => if guarded then
    s!"        if (!{valid}) " ++ "{ lane_count = lane; break; }"
    else s!"        lane_ok &= {valid};"
  let bindings? (used : Array Bool) (ws : Array (Nat × Value)) : Option (Array String) := Id.run do
    let mut terms := #[]
    let (live, folded) := SignedLanes.projections exprs plan cap used ws
    let widths := if fitted then laneWidths plan outputs used folded else #[]
    for (node,i) in plan.body.terms.toList.zipIdx do
      unless live[i]! do continue
      if let .fromInt32 _ signed x := node then
        if plan.checkConversion node then
          let value := exprs.value plan x
          let offset := if signed then signed32Offset value else value
          terms := terms.push (check s!"({offset} <= UINT32_MAX)")
      if let .trunc p k x := node then
        unless prechecked do terms := terms.push (check (PackedLanes.validTrunc p k (exprs.value plan x)))
      if let .imageRead source count dst x := node then
        let actual := exprs.value plan x
        let entry ← match source with
          | .worker worker => do
            let some image := e.toModule.rowImage? worker | return none
            if image.count != count then return none
            pure s!"{image.symbol worker}[{actual}]"
          | .cells slot => do
            let some elem := e.slots[slot]!.ty.sliceElement? | return none
            pure (e.layout.typedCell elem (e.storagePlace slot) actual true)
        terms := terms.push s!"        const {dst.ctype} lv{i} = {entry};"
        continue
      let read? := match node with
        | .read span => some (span.layout, span.view, exprs.index span (some "lane"))
        | .gather view layout index => some (layout, view, exprs.value plan index)
        | _ => none
      if let some (layout,view,index) := read? then
        if [2, 4, 8].contains layout.bytes then
          let src := s!"{source view} + {index}"
          let field := match node with
            | .read s => if paired then s.paired.layout else layout
            | _ => layout
          terms := terms ++ #[s!"        uint{layout.bytes * 8}_t lv{i};", "        {"] ++
            (readElement field src).toArray ++ #[s!"          lv{i} = value;", "        }"]
          continue
      let bits := widths[i]?.getD minBits
      let caps := if node matches .select .. then choiceBounds.get else bounds
      let args := if node.changesFPStatus then floating else exprs
      let some line := SignedLanes.bind? narrow args plan cap caps i node folded[i]! bits | return none
      terms := terms.push line
    return some terms
  let final (ws : Array (Nat × Value)) := ws.map fun (i,v) =>
    s!"        last{i} = {exprs.value plan v};"
  let mut publish := #[]
  for (i,_) in writes do publish := publish ++ #[s!"      {place i} = last{i};"]
  for r in plan.reductions do
    if let some (_,.zero) := mask then
      publish := publish.push s!"      {place r.slot} = 0;"
      continue
    if let some (bits,_) := mask then
      publish := publish ++ #[s!"      uint{bits}_t part{r.slot};",
        s!"      VV_PACK_FLAGS({bits}, flags, part{r.slot});"]
    publish := publish ++ #[s!"      {place r.slot} = {combine r.op (arg (.reg r.slot)) (s!"part{r.slot}")};"]
  let stream := if fitted && mask.isNone then plan.packedWord? else none
  let (saved,regular) := if stream.isSome then (writes, #[]) else match captureOver? with
    | none => (#[],writes)
    | some fieldMax => writes.partition fun (_,v) => fieldMax < plan.wordCap v
  let lastLane? (slots : Array (Nat × Value)) : Option (Array String) := do
    if slots.isEmpty then return #[]
    let terms ← bindings? (plan.body.liveTerms (slots.toList.map Prod.snd)) slots
    return #["      {",s!"        const uint64_t lane = {count} - 1;"] ++ terms ++ final slots ++ #["      }"]
  let some tail := lastLane? saved | return none
  lines := lines ++ tail
  if let some word := stream then
    let span := word.span
    let ptr := s!"{source span.view} + {exprs.index span none}"
    return some (lines ++ packedWord word ptr (place span.cursor) count arg ++ publish)
  let used := if saved.isEmpty then plan.termsFor tests else
    plan.body.liveTerms (outputs.toList.map Prod.snd ++ regular.toList.map Prod.snd)
  if let .checked proof := batch then
    unless proof.tests.isEmpty do
      let args := proof.tests.toList.flatMap fun t => [t.left, t.right]
      let some checks := bindings? (plan.body.liveTerms args (observeFP := false)) #[] | return none
      lines := lines.push "      uint32_t replay = 0;"
      lines := lines ++ iteration plan count schedule move wholeRows ++ checks
      for t in proof.tests do lines := lines.push s!"        replay |= (uint32_t){exprs.test plan bounds t};"
      lines := lines ++ #["      }", "      if (replay) break;"]
  let some terms := bindings? used regular | return none
  let mut payload := terms
  -- Table addresses can obscure the independence of private result rows.
  -- Give each its own observation instead of an operand spanning every lane.
  let rows := if plan.tables.isEmpty then effects.observe.size else 1
  let observed := fun (i : Nat) => if i == 0 then "observed" else s!"observed{i}"
  for (term,i) in effects.observe.toList.zipIdx do
    payload := payload.push (if fitted then s!"        VV_IEEE_OBSERVE(lv{term});"
      else s!"        {observed (i / rows)}.bits[{i % rows}][lane] = lv{term};")
  for t in tests do payload := payload.push s!"        lane_ok &= (uint8_t){exprs.test plan bounds t};"
  for ((span,v),offset) in fields do
    let out := exprs.value plan v
    if let some (.descending t) := move then
      -- The streams are disjoint and the layouts match, even for partial words.
      let address := fun (s : Span) => s!"{source s.view} + {exprs.index s (some "lane")}"
      payload := payload.push s!"        (memcpy)({address span}, {address t.source}, {span.layout.bytes});"
    else if span.layout == .u8 then
      let dst := if writeDirect then s!"{source span.view}[{exprs.index span (some "lane")}]" else s!"lane_bytes[lane][{offset}]"
      payload := payload.push s!"        {dst} = (uint8_t){out};"
    else
      let dst := if writeDirect then s!"{source span.view} + {exprs.index span (some "lane")}"
        else s!"lane_bytes[lane] + {offset}"
      if fields.size > 1 then payload := payload.push "        {"
      if fitted && paired && span.layout != span.paired.layout then
        -- The prefix fits a full little-endian pair. Replace only its low field.
        let pair := span.paired.layout
        let bits := span.layout.bytes * 8
        payload := payload ++ (readElement pair dst).toArray ++
          #[s!"        value = (value & ~(uint64_t)UINT{bits}_MAX) | (uint{bits}_t)({out});"] ++
          (writeElement pair dst).toArray
      else
        payload := payload ++ #[s!"        const uint64_t value = {out};"] ++ (writeElement span.layout dst).toArray
      if fields.size > 1 then payload := payload.push "        }"
  for r in plan.reductions do
    if let some (_,.pack flag) := mask then
      payload := payload.push s!"        flags[lane] = {exprs.value plan flag};"
    else if mask.isNone then
      payload := payload.push s!"        part{r.slot} = {combine r.op (s!"part{r.slot}") (exprs.value plan r.value)};"
  payload := payload ++ final regular
  payload := payload ++ #["      }"]
  let completeGroups := fitted && schedule.period.isNone && move.isNone && !paired &&
    (schedule.tableTail || castGroups plan e.admittedByteLoans)
  let mapped := if completeGroups then
      completeIteration count payload (if schedule.tableTail then some plan.groupWidth else none)
    else iteration plan count schedule move wholeRows ++ payload
  if let some direct := PackedLanes.comparisonFlags? plan mask source arg then
    let some finish := lastLane? regular | return none
    lines := lines ++ #["#ifdef VV_FLAG_VECTORS", "      {"] ++ direct ++ #["      }"] ++ finish ++
      #["#else"] ++ mapped ++ #["#endif"]
  else lines := lines ++ mapped
  unless fitted || effects.observe.isEmpty do
    -- Observe every result without putting a compiler barrier in the lane loop.
    let bits := effects.observe.foldl (fun w i => max w (storageBits (StoredWord.decode bounds[i]!))) minBits
    let init := if prechecked then " = {0}" else ""
    let field := s!"uint{bits}_t bits[{rows}][{batch.capacity}]"
    let mut declarations := #[]
    for i in [:effects.observe.size / rows] do
      let name := observed i
      declarations := declarations.push ("      struct { " ++ field ++ "; } " ++ name ++ init ++ ";")
      lines := lines.push s!"      VV_IEEE_OBSERVE_GROUP({name});"
    lines := declarations.reverse ++ lines
  if casts then lines := lines.push "      if (!lane_ok) { vv_ieee_status_restore(status); break; }"
  else if validating then lines := lines.push "      if (!lane_ok) break;"
  if !writeDirect && !fields.isEmpty then
    let first := fields[0]!.1.1
    -- When arithmetic needs a separate observer, leave the stores at
    -- their element width so both live vectors can stay in registers.
    if fields.size == 1 && first.contiguous && effects.observe.isEmpty then
      lines := lines.push s!"      (memcpy)({source first.view} + {exprs.index first none}, lane_bytes, sizeof lane_bytes);"
    else
      lines := lines.push (s!"      for (uint64_t lane = 0; lane < {count}; ++lane)" ++ " {")
      for ((span,_),offset) in fields do
        lines := lines.push s!"        (memcpy)({source span.view} + {exprs.index span (some "lane")}, lane_bytes[lane] + {offset}, {span.layout.bytes});"
      lines := lines.push "      }"
  if let some view := effects.observeView then
    lines := lines.push s!"      VV_IEEE_OBSERVE_BYTES({source view});"
  if guarded && !publish.isEmpty then
    return some (lines ++ #["      if (lane_count) {"] ++ publish ++ #["      }"])
  return some (lines ++ publish)

def boundPlace (e : Emitter) (plan : Plan e.proc) (i : Nat) : String :=
  if plan.selects i then s!"lane_view{i}" else e.place i

def bindChoices (e : Emitter) (plan : Plan e.proc) : Array String := Id.run do
  let mut lines := #[]
  let place := boundPlace e plan
  for choice in plan.streams.choices do
    let test := condition e.arg choice.test
    let (primary,other) := (e.place choice.view, e.place choice.alternative)
    let (left,right) := if choice.primaryOnTrue then (primary,other) else (other,primary)
    let selected := fun field => s!"{test} ? {left}.{field} : {right}.{field}"
    lines := lines.push ("  const vv_bytes " ++ place choice.view ++ " = {" ++
      selected "data" ++ ", " ++ selected "len" ++ "};")
  return lines

private def enough (e : Emitter) (plan : Plan e.proc) (minimum : Nat) : String :=
  let start := e.place plan.counter
  let stop := e.arg plan.limit
  s!"{start} < {stop} && {stop} - {start} >= UINT64_C({minimum})"

/-- The extent plan leaves at most one pair of rows to check for
    fit and independence. Emit the ordinary groups and an optional tail. -/
private def wholeRow? (e : Emitter) (plan : Plan e.proc) (schedule : Grouping)
    (clipped : Thunk String) : Option (Array String) := do
  let .rows size check := plan.mapExtent | none
  let step := plan.naturalBatch
  let cursor := e.place plan.counter
  let chunk : Nat → Option (Array String) := fun width => do
    let batch := if width == step then Batch.fixed width else .fitted (toString width)
    let body ← group? e plan #[] {schedule with batch}
    return body ++ plan.cursors.map fun i => s!"      {e.place i} += {width};"
  let tail := size % step
  let mut lines := #[s!"      while ({cursor} < {size-tail}) " ++ "{"] ++ (← chunk step) ++ #["      }"]
  if tail > 0 then lines := lines ++ (← chunk tail)
  let some (dst,src) := check | return lines
  let origin := fun (s : Span) => s.base.elim "0" (·.expr e.arg)
  let len := s!"(uint64_t){e.place dst.view}.len"
  let bytes := size * dst.scale
  return #[
    s!"  const uint64_t a = {origin dst}, b = {origin src};",
    "  const uint64_t last = a < b ? b : a, gap = last - (a < b ? a : b);",
    s!"  if (!{cursor} && {len} >= {bytes} && last <= {len} - {bytes}) " ++ "{",
    s!"    if (gap - UINT64_C(1) >= {bytes-1}) " ++ "{"] ++ lines ++ #["    }", "  } else", clipped.get]

/-- Each backward field is independent of the forward output. The ordinary
    lane expression can use the same wrapped prefix as a descending copy.
    Its fitted tests already exclude descending fields from arithmetic bounds. -/
private def descendingInput (plan : Plan p) (admitted : Bool) : Bool := Id.run do
  let #[src] := plan.body.reads | return false
  unless src.descending do return false
  let some (dst,_) := plan.body.singleStore? | return false
  return dst.contiguous && src.cursor == plan.counter && dst.cursor == plan.counter &&
    plan.body.windows.isEmpty && !plan.hasGather &&
    plan.stridedMapCandidate && (plan.disjoint? admitted src.view dst.view).isSome

/-- Clip to the physical byte streams, then run their selected transfer, map
or validation groups. The source header resumes at the first unprocessed lap. -/
private def ordered (e : Emitter) (plan : Plan e.proc) (writes : Array (Nat × Value))
    (groups : Thunk Grouping) (share branch : Bool) : String := Id.run do
  let place := boundPlace e plan
  let arg := e.arg
  let idx := arg (.reg plan.counter)
  let stop := arg plan.limit
  let extent := fun view => s!"(uint64_t){place view}.len"
  let block := fun (body : Array String) => String.intercalate "\n" ("{" :: (body.push "}").toList)
  let distance := fun (limit : String) => s!"  uint64_t lane_count = {idx} < {limit} ? {limit} - {idx} : 0;"
  let coverage := plan.mapExtent
  let paired := plan.paired?
  let move := plan.fieldMove? e.admittedByteLoans
  let packed := move matches some .paired
  let reversed := plan.storedPrefix.isSome || (move matches some (.descending _))
  let mut lines := #[]
  if let .batch width fromZero := coverage then
    let size := s!"UINT64_C({width})"
    let last := if fromZero then size else s!"({idx} + {size})"
    let fits := if !fromZero then enough e plan width
      else if plan.limit == .lit width.toUInt64 then s!"{idx} == 0"
      else s!"{idx} == 0 && {stop} == {size}"
    let bounds := (Span.endpoints plan.spans).map fun s =>
      s!"{last} <= ({s.cCapacity arg (extent s.view)})"
    let apart := plan.cSeparationTests size place arg e.admittedByteLoans
    let gate := String.intercalate " && " (fits :: bounds ++ apart)
    -- Stage a complete group for one contiguous commit. A shorter
    -- fixed range can write its cells without a partial record copy.
    let batch := if width == plan.groupWidth then Batch.fixed width else .fitted size
    let some body := group? e plan writes {groups.get with batch} (place := place) (share := share)
      | return "{}"
    let advance := plan.cursors.map fun i => s!"      {place i} += {size};"
    return "if (" ++ gate ++ ") " ++ block (body ++ advance)
  if coverage == .clipped then
    lines := #[s!"  uint64_t lane_limit = {idx} < {stop} ? {stop} : 0;"]
    for s in Span.endpoints plan.spans do
      let cap := s.cCapacity arg (extent s.view)
      lines := lines.push s!"  if (lane_limit > {cap}) lane_limit = {cap};"
    lines := lines.push (distance "lane_limit")
  else
    lines := #[distance stop] ++ bindChoices e plan
    if let some m := paired then lines := lines ++ m.cPrefix place arg
    else
      let spans := if packed then plan.spans.map Span.paired else plan.spans
      let backward := reversed || descendingInput plan e.admittedByteLoans
      for s in Span.endpoints spans do
        lines := lines.push (s.cClipPrefix arg (extent s.view) (reverse := backward))
  -- The next value depends on this lap's carry. Reuse the ordinary
  -- typed cell and retire it before evaluating its successor.
  if let some .ordered := plan.storedPrefix then
    let schedule := {groups.get with batch := .fitted "1"}
    let some body := group? e plan writes schedule (place := place) | return "{}"
    let advance := plan.cursors.map fun i => s!"    {place i} += 1;"
    return block (lines ++ #["  while (lane_count) {"] ++ body ++ advance ++ #["    --lane_count;","  }"])
  if let some (.packed scan) := plan.storedPrefix then
    let some body := PrefixLanes.render? e plan scan arg place | return "{}"
    return block (lines ++ body)
  if let some transfer := plan.bulkTransfer? move then
    let address := fun (s : Span) lane => s!"{place s.view}.data + {s.indexExpr arg lane}"
    let src := transfer.source
    let dst := transfer.destination
    let width := src.layout.bytes
    lines := lines ++ #["  if (lane_count > 1) {", "    const uint64_t skip = lane_count - 1;"]
    if reversed then
      -- Both ranges are disjoint. The last copied lap starts at the lowest address.
      let first := some "(skip - 1)"
      lines := lines.push s!"    (memcpy)({address dst first}, {address src first}, (size_t)(skip * {width}));"
    else
      lines := lines.push s!"    vv_copy_ordered({address dst none}, {address src none}, (size_t)(skip * {width}), {width}, false);"
    for i in plan.cursors do lines := lines.push s!"    {place i} += skip;"
    return block (lines.push "  }")
  let schedule := groups.get
  let fitted := schedule.direct
  let effects := schedule.effects
  let mask := plan.maskReduction?
  let limit := if fitted && mask.isNone then (plan.reductions.toList.filterMap fun r =>
      r.lapLimit? plan (r.partialBits plan true)).min? else none
  let schedule := if limit.isSome then {schedule with batch := .fitted "lane_batch"} else schedule
  -- A wide final value need not widen the arithmetic of every store.
  let wide? : Option Nat := do
    guard (fitted && plan.reductions.isEmpty && schedule.period.isNone && !plan.hasFloat)
    let cap := plan.body.fields.foldl (fun w (s,_) => max w s.layout.maxValue.toNat) 0
    guard (cap < StoredWord.wordMax && writes.any fun (slot,value) =>
      e.proc.occupiedAt plan.header slot && cap < plan.wordCap value)
    return cap
  -- A strided map establishes independence across laps over the clipped
  -- prefix. Capture the final wide words before an in-place store. Packed
  -- fields without a native integer width keep the ordinary final lap.
  let peel := wide?.isSome && !(plan.stridedMapCandidate &&
    plan.spans.all (fun s => [1,2,4,8].contains s.layout.bytes))
  let writes := if peel then #[] else if wide?.isNone then writes else
    writes.filter fun w => e.proc.occupiedAt plan.header w.1
  -- A fitted map checks separation over the full prefix. Its integer
  -- operands stay valid from preflight through this group's writes.
  let mut schedule := schedule
  if effects.mayRefuse && plan.fittedMap && !plan.hasGather &&
      plan.reductions.isEmpty && move.isNone && paired.isNone && schedule.period.isNone then
    if effects.check == .beforeEffects && effects.observe.isEmpty && schedule.tests.isEmpty then
      schedule := { schedule with batch := .guarded }
    else if let some proof := plan.conversionPreflight? (plan.termsFor schedule.tests) writes then
      schedule := { schedule with batch := .checked proof }
  let count := schedule.batch.extent
  let body? := group? e plan writes schedule mask place (paired := paired.isSome || packed)
    (move := move) (wholeRows := plan.independentPlanes e.admittedByteLoans ||
      (branch && plan.independentLaps e.admittedByteLoans))
    (captureOver? := if peel then none else wide?) (share := share)
  -- Packed groups advance the cursors and consume the same clipped count.
  -- A total map can finish any remaining laps in order. A checked cast
  -- must instead resume at the original header after an exceptional group.
  let mut fallback := false
  if plan.hasFloat then
    -- A C compiler may vectorize the ordinary grouped schedule too.
    -- Unmasked traps need the original loop and its ordered stores.
    let check := e.fpEnvironment && !e.admittedFP && !plan.body.ambient
    if check then lines := lines.push "  if (lane_count && !vv_ieee_admitted()) lane_count = 0;"
    let replay := fun lanes => if effects.mayRefuse then #["        break;"] else
      (group? e plan writes (schedule.replay lanes) (place := place)).getD #["        break;"]
    if let some (target,packed) := PackedLanes.render? plan writes place arg e.admittedByteLoans
        (e.admittedFP || check) replay effects.check share then
      -- Some casts require an explicit vector operation. On other
      -- targets fall through to the original checked loop.
      if body?.isNone then
        return block (#["#if " ++ target] ++ lines ++ #[packed, "#endif"])
      fallback := !fitted
      lines := lines ++ #["#if " ++ target, packed, if fallback then "#else" else "#endif"]
  let some body := body? | return "{}"
  if let some period := schedule.period then
    lines := lines.push s!"  lane_count -= lane_count % {period};"
  let controls := if plan.body.ambient then ["vv_ieee_ambient_lanes()"] else []
  let cursors := fun (n : String) => plan.cursors.map fun i => s!"      {place i} += {n};"
  let direct := fun (body : Array String) =>
    let separate := if plan.stridedMapCandidate && paired.isNone then
      plan.cSeparationTests "lane_count" place arg e.admittedByteLoans
      else []
    let active := match mask with
      | some (bits,_) => s!"lane_count == {bits}"
      | none => if peel then "lane_count > 1" else "lane_count"
    let guards := String.intercalate " && " ([active] ++ controls ++ separate)
    let start := #[s!"  if ({guards})" ++ " {"]
    let start := if peel then start.push "    --lane_count;" else start
    start ++ body ++ cursors "lane_count" ++ #["  }"]
  let bounded := fun (cap : String) =>
    s!"      const uint64_t lane_batch = lane_count < {cap} ? lane_count : {cap};"
  if let some cap := limit then
    lines := lines ++ #["  while (lane_count) {", bounded s!"UINT64_C({cap})"]
  else if fitted then
    let ordinary := Thunk.mk fun _ => block (lines ++ direct body)
    if move.isNone && paired.isNone then
      if let some whole := wholeRow? e plan schedule ordinary then return block whole
    return ordinary.get
  else
    -- In a fitted lap every read precedes the stores. A single ordered
    -- window therefore preserves even a write into the next lap's input.
    let orderedStore := (schedule.batch matches .guarded) && plan.body.stores.size == 1
    let separate := if orderedStore then [] else
      plan.cSeparationTests "lane_count" place arg e.admittedByteLoans
    let checked := schedule.batch matches .checked _
    let full := s!"lane_count >= {schedule.batch.capacity}"
    let active := if checked then "lane_count" else full
    let guard := String.intercalate " && " ([full] ++ controls ++ separate)
    lines := lines.push ("  if (" ++ guard ++ ") {")
    unless schedule.batch matches .guarded do lines := lines.push (s!"    while ({active})" ++ " {")
    if checked then lines := lines.push (bounded schedule.batch.capacity)
  lines := lines ++ body ++ cursors count
  if limit.isSome then lines := lines.push "      lane_count -= lane_batch;"
  else unless fitted || (schedule.batch matches .guarded) do
    lines := lines ++ #[s!"      lane_count -= {count};", "    }"]
  lines := lines.push "  }"
  if fallback then lines := lines.push "#endif"
  -- A total map needs no further checks inside its clipped range. For
  -- a tail, observe each value directly instead of staging a full group.
  if !effects.observe.isEmpty && !effects.mayRefuse && plan.fittedMap &&
      plan.reductions.isEmpty && plan.compactionWidth?.isNone then
    let tail := {schedule with batch := .fitted "lane_count"}
    if let some rest := group? e plan writes tail mask place
        (paired := paired.isSome || packed) (move := move) (share := share) then
      lines := lines ++ direct rest
  return block lines

/-- A native SIMD version uses only instructions enabled for the translation
    unit. Other targets still consume the checked, ordered lane schedule. -/
private def renderPlan (e : Emitter) (plan : Plan e.proc) (minimum := 0) (share := false) (branch := false) : String := Id.run do
  let writes := plan.writebacks.filter fun (slot, _) => !e.discardedDivResults.contains slot
  let groups := Thunk.mk fun _ => grouping plan e.slots
  let orderedBody := ordered e plan writes groups share branch
  let minimum := minimumCount plan groups minimum
  let covered := match plan.mapExtent with
    | .batch n _ => n
    | _ => 1
  let tests := if minimum ≤ covered then [] else [enough e plan minimum]
  let tests := tests ++ plan.cGatherTests e.slots (fun i => e.storagePlace i) e.arg e.admittedByteLoans
  let guardLength := fun (body : String) => if tests.isEmpty then body else
    "if (" ++ String.intercalate " && " tests ++ ") " ++ "{" ++ "\n" ++ body ++ "\n}"
  return guardLength orderedBody

private def renderArms (e : Emitter) (split : Loops.Lanes.Split e.proc)
    (minimum : Nat) (share : Bool) : String :=
  let arm := fun p => "{\n" ++ renderPlan e p minimum share (split.branches.length > 1) ++ "\n}"
  let branches := split.branches.map fun (key,p) =>
    let test := condition e.arg key
    s!"if ({test}) " ++ arm p
  String.intercalate " else " (branches ++ [arm split.fallback])

def renderSplit (e : Emitter) (split : Loops.Lanes.Split e.proc) (minimum : Nat) : String :=
  let guard_ := enough e split.fallback (max minimum split.fallback.naturalBatch)
  s!"if ({guard_})" ++ " {\n" ++ renderArms e split 0 false ++ "\n}"

def render (e : Emitter) (plan : Plan e.proc) (minimum := 0) (share := false) : String :=
  if let some split := plan.resultSplit? then renderArms e split minimum share
  else renderPlan e plan minimum share

def renderChoices (e : Emitter) (choices : Loops.Lanes.CallChoices e.proc) (minimum : Nat)
    (fallback : Statement) : Statement :=
  let field := e.arg (.reg choices.selector)
  let first := choices.arms.head?
  let ready := first.map (fun v => enough e v (max minimum v.naturalBatch))
  let options := choices.variants.toList.map fun (key,variant) =>
    let body := variant.elim (fun v => render e v) (fun x => renderArms e x 0 false)
    s!"case {e.arg (.lit key)}:" ++ " {\n" ++ body ++ "\nbreak; }"
  -- A short trip and an unselected value both enter the displaced schedule.
  let head := "{\nbool selected = (" ++ ready.getD "0" ++ ");\nif (selected) {\n" ++
    s!"switch ({field}) " ++ "{\n" ++ String.intercalate "\n" options ++
    "\ndefault: selected = false;\n}\n}\nif (!selected) {\n"
  Statement.text head ++ fallback ++ "\n}\n}"

end Vive.Core.Native.LoopLanes
