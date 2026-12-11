-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.LaneSchedule
import Vive.Core.Native.PackedWord
import Vive.Core.Native.Scalar
import Vive.Core.Native.SignedLanes
import Vive.Core.CByteIO

/-! Evaluate each lap in source order and publish a fitted or staged group. -/
namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

/-- The value contributing one flag may keep selected bits of a cell. -/
private def flagCell? (body : Body) (v : Value) : Option (Span × Option UInt64) := do
  let .term i := v | none
  match ← body.terms[i]? with
  | .read s => return (s, none)
  | .binary .band (.term j) (.literal m) | .binary .band (.literal m) (.term j) =>
    let .read s ← body.terms[j]? | none
    return (s, some m)
  | _ => none

/-- A fitted flag fold reads a full row. Compare at its unsigned cell
    width before narrowing the predicates to bytes for the mask pack.
    Larger batches keep the host's ordinary lane tiling. -/
private def comparisonFlags? (plan : Plan p) (mask : Option (Nat × FlagFold))
    (source : Nat → String) (arg : Arg → String) : Option (Array String) := do
  let (n, .pack (.term i)) ← mask | none
  guard (n ≤ 32 && !plan.hasFloat)
  let .select test (.literal yes) (.literal no) ← plan.body.terms[i]? | none
  guard (yes ≤ 1 && no ≤ 1 && yes != no)
  let operands (lane other : Value) (reverse : Bool) := do
    let (span, keep?) ← flagCell? plan.body lane
    let key ← other.arg?
    return (span, keep?, key, reverse)
  let (span, keep?, key, reverse) ← operands test.left test.right false <|> operands test.right test.left true
  guard (span.contiguous && [ByteLayout.u8, .u16le, .u32le, .u64le].contains span.layout)
  if let .reg k := key then guard (!plan.cursors.contains k)
  let cmp (lane key : String) :=
    let both := if reverse then C.compare test.cmp key lane else C.compare test.cmp lane key
    if test.takeTrue == (yes == 1) then "(" ++ both ++ ")" else "!(" ++ both ++ ")"
  let bits := span.layout.bytes * 8
  let ty := s!"uint{bits}_t"
  let lane := match keep? with
    | none => "values"
    | some m => s!"(values & ({ty}){arg (.lit m)})"
  let pred := cmp lane s!"({ty})key"
  let flags := s!"__builtin_convertvector(-(cells)({pred}), octets)"
  -- Every cell is less than an oversized key. The same relation on
  -- 0 and 1 gives the uniform result before narrowing that key.
  let truth := if bits == 64 then flags else s!"key > UINT{bits}_MAX ? (octets)(uint8_t)({cmp "0" "1"}) : {flags}"
  return #[
    s!"        typedef {ty} cells __attribute__((ext_vector_type({n})));",
    s!"        typedef uint8_t octets __attribute__((ext_vector_type({n})));",
    s!"        const uint64_t key = {arg key};",
    "        cells values;",
    s!"        (memcpy)(&values, {source span.view} + {span.indexExpr arg}, sizeof values);",
    s!"        octets truth = {truth};",
    "        (memcpy)(flags, &truth, sizeof truth);"]

private def combine (op : Combine) (a b : String) :=
  op.apply (fun bin => C.binary bin a b)
    s!"(({a}) < ({b}) ? ({a}) : ({b}))" s!"(({a}) < ({b}) ? ({b}) : ({a}))"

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
def group? (frame : LaneFrame p) (schedule : Grouping) (mask : Option (Nat × FlagFold) := none)
    (paired : Bool := false) (move : Option FieldMove := none)
    (wholeRows := false) (captureOver? : Option Nat := none) (share := false) : Option (Array String) := Id.run do
  let plan := frame.plan
  -- Keep the original branches unless the target preserves explicit
  -- selection of neutral operands before performing arithmetic.
  if plan.body.floatMode == .predicated then return none
  let arg := frame.arg
  let place := frame.place
  let writes := frame.writes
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
    LaneInputs.bind frame "lane_env" (share && !casts) (fitted && tables != .indirect)
  let mut lines := initial
  let mix := fun (x : String) => s!"VV_IEEE_MIX(lane_env, {x})"
  let facts := plan.castFacts
  let exprs : Syntax := {
    zeros := C.countZeros,
    word := arg, binary := fun op x y => C.binary op ("(uint64_t)(" ++ x ++ ")") ("(uint64_t)(" ++ y ++ ")") frame.namePrefix, compare := C.compare,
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
      let arg := if casts then s!"{LaneInputs.validTrunc p k x} ? {x} : 0" else x
      let signed := if facts.kind p k value == .u64 then "" else "(int64_t)"
      s!"(uint64_t){signed}vv_ieee_{p.spelling}({arg})",
    scalar := fun op => scalarExpression id id op,
    extent, term := SignedLanes.word narrow }
  let floating := { exprs with
    word := captured
    term := fun i => if LaneInputs.needsMix plan (.term i) then mix (exprs.term i) else exprs.term i }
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
  for (i,_) in writes do lines := lines.push s!"      uint64_t last{i} = 0;"
  for r in plan.reductions do
    if let some (bits,.pack _) := mask then
      lines := lines.push s!"      uint8_t flags[{bits}];"
    else if mask.isNone then
      let bits := r.partialBits plan fitted
      let value := r.op.identity.toNat % 2^bits
      let init := if value == 0 then "0" else s!"UINT64_C({value})"
      lines := lines.push s!"      uint{bits}_t part{r.slot} = {init};"
  let cap := plan.operandCap frame.storedWords
  let bounds := plan.wordBounds.get
  let choiceBounds := Thunk.mk fun _ => plan.operandBounds frame.slots frame.storedWords
  -- The current lap has changed neither memory nor floating status.
  -- Only advance past the preceding, fully published laps.
  let check := fun valid => if guarded then
    s!"        if (!{valid}) " ++ "{ lane_count = lane; break; }"
    else s!"        lane_ok &= {valid};"
  let bindings? (used : Array Bool) (ws : Array (Nat × Value)) : Option (Array String) := Id.run do
    let mut terms := #[]
    let (live, folded) := SignedLanes.projections exprs plan cap used ws
    let widths := if fitted then laneWidths plan outputs used folded else #[]
    for h : i in [:plan.body.terms.size] do
      unless live[i]! do continue
      let node := plan.body.terms[i]
      if let .fromInt32 _ signed x := node then
        if plan.checkConversion node then
          let value := exprs.value plan x
          let offset := if signed then signed32Offset value else value
          terms := terms.push (check s!"({offset} <= UINT32_MAX)")
      if let .trunc p k x := node then
        unless prechecked do terms := terms.push (check (LaneInputs.validTrunc p k (exprs.value plan x)))
      if let .imageRead source count dst x := node then
        let some entry := frame.imageEntry? source count (exprs.value plan x) | return none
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
  for (i,_) in writes do publish := publish.push s!"      {place i} = last{i};"
  for r in plan.reductions do
    if let some (_,.zero) := mask then
      publish := publish.push s!"      {place r.slot} = 0;"
      continue
    if let some (bits,_) := mask then
      publish := publish ++ #[s!"      uint{bits}_t part{r.slot};",
        s!"      VV_PACK_FLAGS({bits}, flags, part{r.slot});"]
    publish := publish.push s!"      {place r.slot} = {combine r.op (arg (.reg r.slot)) (s!"part{r.slot}")};"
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
  for h : i in [:effects.observe.size] do
    let term := effects.observe[i]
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
  payload := payload.push "      }"
  let completeGroups := fitted && schedule.period.isNone && move.isNone && !paired &&
    (schedule.tableTail || castGroups plan frame.admittedByteLoans)
  let mapped := if completeGroups then
      completeIteration count payload (if schedule.tableTail then some plan.groupWidth else none)
    else iteration plan count schedule move wholeRows ++ payload
  if let some direct := comparisonFlags? plan mask source arg then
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

end Vive.Core.Native.LoopLanes
