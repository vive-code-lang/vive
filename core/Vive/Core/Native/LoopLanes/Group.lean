-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Native.LoopLanes.Bindings
import Vive.Core.Native.LoopLanes.Output
import Vive.Core.Native.PackedWord

/-! Evaluate each lap in source order and publish a fitted or staged group. -/
namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

/-- Every store and input stream must be independent across laps to
    advertise vector safety. A full-word table map has no narrow
    stores to pack and no sample to reuse inside a group. Expose one
    lane at a time to the vectorizer while retaining the same prefix. -/
private def iteration (plan : Plan p) (count : String) (schedule : Grouping)
    (move : Option FieldMove) (wholeRows : Bool) : Array String := Id.run do
  let independent := schedule.direct && (plan.stridedMapCandidate || wholeRows) && !(move matches some (.descending _))
  let mut lines := if independent && !plan.hasGather && !(plan.mapExtent matches .clipped (some _)) then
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

structure Group where
  lines : Array String
  /-- A loop over a rounded count with no setup or publication outside its iterations. -/
  periodicLoop : Bool := false

/-- Run a fitted or staged group and publish the last lap's register values.
    The caller advances the cursors once the group has committed. -/
def renderGroup? (frame : LaneFrame p) (schedule : Grouping) (mask : Option (Nat × FlagFold) := none)
    (paired : Bool := false) (move : Option FieldMove := none)
    (wholeRows := false) (captureOver? : Option Nat := none) (share := false) : Option Group := do
  let plan := frame.plan
  -- Keep the original branches unless the target preserves explicit
  -- selection of neutral operands before performing arithmetic.
  guard (plan.body.floatMode != .predicated)
  let writes := frame.writes
  let ⟨batch, tests, effects, _, _⟩ := schedule
  let count := batch.extent
  let fitted := schedule.direct
  let validating := !tests.isEmpty
  let casts := schedule.speculativeCasts
  let b := Bindings.prepare frame schedule paired share
  let exprs := b.exprs
  let source := b.inputs.source
  let bounds := plan.wordBounds.get
  let observed := Output.observations b
  let stream := if fitted && mask.isNone then plan.packedWord? else none
  let fields := if stream.isSome then {} else Output.stores b move
  let mut lines := observed.init ++ b.inputs.lines ++ fields.init
  if casts then lines := lines.push "      const vv_ieee_status status = vv_ieee_status_read();"
  if validating || casts then lines := lines.push s!"      uint{schedule.predicateBits}_t lane_ok = 1;"
  let regs := Output.registers b mask
  lines := lines ++ regs.init
  let (saved,regular) := if stream.isSome then (writes, #[]) else match captureOver? with
    | none => (#[],writes)
    | some fieldMax => writes.partition fun (_,v) => fieldMax < plan.wordCap v
  lines := lines ++ (← b.lastLane? saved)
  if let some word := stream then
    let span := word.span
    let ptr := span.cAddress source exprs.word
    return { lines := lines ++ packedWord word ptr (frame.place span.cursor) count frame.arg ++ regs.finish }
  let used := if saved.isEmpty then plan.termsFor tests else
    plan.body.liveTerms (b.fields.toList.map Prod.snd ++ regular.toList.map Prod.snd)
  if let .checked proof := batch then
    unless proof.tests.isEmpty do
      let args := proof.tests.toList.flatMap fun t => [t.left, t.right]
      let checks ← b.terms? (plan.body.liveTerms args (observeFP := false)) #[]
      lines := lines.push "      uint32_t replay = 0;"
      lines := lines ++ iteration plan count schedule move wholeRows ++ checks
      for t in proof.tests do lines := lines.push s!"        replay |= (uint32_t){exprs.test plan bounds t};"
      lines := lines ++ #["      }", "      if (replay) break;"]
  let terms ← b.terms? used regular
  let mut payload := terms ++ observed.lap
  for t in tests do payload := payload.push s!"        lane_ok &= (uint8_t){exprs.test plan bounds t};"
  payload := (payload ++ fields.lap ++ regs.lap ++ b.save regular).push "      }"
  let completeGroups := fitted && schedule.period.isNone && move.isNone && !paired &&
    (schedule.tableTail || castGroups plan frame.admittedByteLoans)
  let mapped := if completeGroups then
      completeIteration count payload (if schedule.tableTail then some plan.groupWidth else none)
    else iteration plan count schedule move wholeRows ++ payload
  let mut finish := observed.finish
  if casts then finish := finish.push "      if (!lane_ok) { vv_ieee_status_restore(status); break; }"
  else if validating then finish := finish.push "      if (!lane_ok) break;"
  finish := finish ++ fields.finish
  if let some view := effects.observeView then
    finish := finish.push s!"      VV_IEEE_OBSERVE_BYTES({source view});"
  finish := if (batch matches .guarded) && !regs.finish.isEmpty then
    finish ++ #["      if (lane_count) {"] ++ regs.finish ++ #["      }"]
    else finish ++ regs.finish
  if let some direct := Output.comparisonFlags? b mask then
    let last ← b.lastLane? regular
    lines := lines ++ #["#ifdef VV_FLAG_VECTORS", "      {"] ++ direct ++ #["      }"] ++ last ++ #["#else"]
    return { lines := lines ++ mapped ++ #["#endif"] ++ finish }
  let periodicLoop := schedule.period.isSome && lines.isEmpty && finish.isEmpty
  return ⟨lines ++ mapped ++ finish,periodicLoop⟩

def group? (frame : LaneFrame p) (schedule : Grouping) (paired := false)
    (wholeRows := false) (share := false) : Option (Array String) :=
  (renderGroup? frame schedule (paired:=paired) (wholeRows:=wholeRows) (share:=share)).map Group.lines

end Vive.Core.Native.LoopLanes
