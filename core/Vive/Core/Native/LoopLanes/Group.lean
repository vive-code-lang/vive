-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.LaneSchedule
import Vive.Core.Native.LoopLanes.Output
import Vive.Core.Native.PackedWord
import Vive.Core.Native.Scalar
import Vive.Core.Native.SignedLanes
import Vive.Core.CByteIO

/-! Evaluate each lap in source order and publish a fitted or staged group. -/
namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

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
  let validating := !tests.isEmpty
  let casts := effects.mayRefuse && !prechecked && !guarded
  let extent := fun view => s!"(uint64_t){place view}.len"
  let narrow := SignedLanes.ranges? plan
  let ⟨initial,source,captured⟩ :=
    LaneInputs.bind frame "lane_env" (share && !casts) (fitted && tables != .indirect)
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
  -- Keep staged floating predicates at least as wide as packed operands.
  -- Narrower temporaries can force a smaller vector or a scalar loop.
  let minBits := if effects.staged then 32 else 8
  let observed := Output.observations plan schedule minBits
  let stream := if fitted && mask.isNone then plan.packedWord? else none
  let outputs := plan.body.fields
  let fields := if stream.isSome then {} else Output.stores plan schedule outputs exprs source paired move
  let mut lines := observed.init ++ initial ++ fields.init
  if casts then lines := lines.push "      const vv_ieee_status status = vv_ieee_status_read();"
  if validating || casts then lines := lines.push s!"      uint{minBits}_t lane_ok = 1;"
  let regs := Output.registers frame exprs fitted mask
  lines := lines ++ regs.init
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
          terms := (terms.push s!"        uint{layout.bytes * 8}_t lv{i};").push "        {"
          terms := terms.appendList (readElement field src)
          terms := (terms.push s!"          lv{i} = value;").push "        }"
          continue
      let bits := widths[i]?.getD minBits
      let caps := if node matches .select .. then choiceBounds.get else bounds
      let args := if node.changesFPStatus then floating else exprs
      let some line := SignedLanes.bind? narrow args plan cap caps i node folded[i]! bits | return none
      terms := terms.push line
    return some terms
  let final (ws : Array (Nat × Value)) := ws.map fun (i,v) =>
    s!"        last{i} = {exprs.value plan v};"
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
    let ptr := span.cAddress source exprs.word
    return some (lines ++ packedWord word ptr (place span.cursor) count arg ++ regs.finish)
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
  let mut payload := terms ++ observed.lap
  for t in tests do payload := payload.push s!"        lane_ok &= (uint8_t){exprs.test plan bounds t};"
  payload := (payload ++ fields.lap ++ regs.lap ++ final regular).push "      }"
  let completeGroups := fitted && schedule.period.isNone && move.isNone && !paired &&
    (schedule.tableTail || castGroups plan frame.admittedByteLoans)
  let mapped := if completeGroups then
      completeIteration count payload (if schedule.tableTail then some plan.groupWidth else none)
    else iteration plan count schedule move wholeRows ++ payload
  if let some direct := Output.comparisonFlags? plan mask source arg then
    let some finish := lastLane? regular | return none
    lines := lines ++ #["#ifdef VV_FLAG_VECTORS", "      {"] ++ direct ++ #["      }"] ++ finish ++
      #["#else"] ++ mapped ++ #["#endif"]
  else lines := lines ++ mapped
  lines := lines ++ observed.finish
  if casts then lines := lines.push "      if (!lane_ok) { vv_ieee_status_restore(status); break; }"
  else if validating then lines := lines.push "      if (!lane_ok) break;"
  lines := lines ++ fields.finish
  if let some view := effects.observeView then
    lines := lines.push s!"      VV_IEEE_OBSERVE_BYTES({source view});"
  if guarded && !regs.finish.isEmpty then
    return some (lines ++ #["      if (lane_count) {"] ++ regs.finish ++ #["      }"])
  return some (lines ++ regs.finish)

end Vive.Core.Native.LoopLanes
