-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneWorker
import Vive.Core.Native.LoopLanes.Group
import Vive.Core.Native.PackedLanes
import Vive.Core.Native.PrefixLanes

/-! Fit the prefix and select complete groups, replay and scalar tails. -/
namespace Vive.Core.Native.LoopLanes
open Vive.C (Statement)
open Loops.Lanes

private def enough (e : Emitter) (plan : Plan e.proc) (minimum : Nat) : String :=
  let start := e.place plan.counter
  let stop := e.arg plan.limit
  s!"{start} < {stop} && {stop} - {start} >= UINT64_C({minimum})"

/-- The extent plan leaves at most one pair of rows to check for
    fit and independence. Emit the ordinary groups and an optional tail. -/
private def wholeRow? (e : Emitter) (frame : LaneFrame e.proc) (schedule : Grouping)
    (clipped : Thunk String) : Option (Array String) := do
  let plan := frame.plan
  let .rows size check := plan.mapExtent | none
  let step := plan.naturalBatch
  let cursor := e.place plan.counter
  let frame := {frame with writes := #[], place := e.place}
  let chunk : Nat → Option (Array String) := fun width => do
    let batch := if width == step then Batch.fixed width else .fitted (toString width)
    let body ← group? frame {schedule with batch}
    return frame.advance body (toString width)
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

private def block (body : Array String) :=
  body.foldl (fun text line => text ++ "\n" ++ line) "{" ++ "\n}"

private def fixedBatch? (e : Emitter) (frame : LaneFrame e.proc) (schedule : Grouping)
    (width : Nat) (fromZero share : Bool) : Option String := do
  let plan := frame.plan
  let arg := frame.arg
  let idx := arg (.reg plan.counter)
  let size := s!"UINT64_C({width})"
  let last := if fromZero then size else s!"({idx} + {size})"
  let fits := if !fromZero then enough e plan width
    else if plan.limit == .lit width.toUInt64 then s!"{idx} == 0"
    else s!"{idx} == 0 && {arg plan.limit} == {size}"
  let bounds := (Span.endpoints plan.spans).map fun s =>
    s!"{last} <= ({s.cCapacity arg (frame.extent s.view)})"
  let apart := frame.separationTests size
  let gate := String.intercalate " && " (fits :: bounds ++ apart)
  -- Stage a complete group for one contiguous commit. A shorter
  -- fixed range can write its cells without a partial record copy.
  let batch := if width == plan.groupWidth then Batch.fixed width else .fitted size
  let body ← group? frame {schedule with batch} (share := share)
  return "if (" ++ gate ++ ") " ++ block (frame.advance body size)

/-- The prefix accepted by the selected physical streams. Retain the move
    and pairing decisions used to calculate it for the body that consumes it. -/
private structure Window where
  lines : Array String
  pairedMap : Bool
  move : Option FieldMove
  reversed : Bool

private def clip (e : Emitter) (frame : LaneFrame e.proc) : Window := Id.run do
  let plan := frame.plan
  let arg := frame.arg
  let idx := arg (.reg plan.counter)
  let stop := arg plan.limit
  let distance := fun (limit : String) => s!"  uint64_t lane_count = {idx} < {limit} ? {limit} - {idx} : 0;"
  let paired := plan.paired?
  let move := plan.fieldMove? frame.admittedByteLoans
  let packed := move matches some .paired
  let reversed := plan.storedPrefix.isSome || (move matches some (.descending _))
  let mut lines := #[]
  if plan.mapExtent matches .clipped _ then
    lines := #[s!"  uint64_t lane_limit = {idx} < {stop} ? {stop} : 0;"]
    for s in Span.endpoints plan.spans do
      let bytes := frame.extent s.view
      let cap := s.cCapacity arg bytes
      -- A final field need not include the record's trailing padding.
      let cap := if s.scale == s.layout.bytes then cap else
        s!"({cap} + ({bytes} % {arg (.lit s.scale.toUInt64)} >= {s.layout.bytes}))"
      lines := lines.push s!"  if (lane_limit > {cap}) lane_limit = {cap};"
    lines := lines.push (distance "lane_limit")
  else
    lines := #[distance stop] ++ bindChoices e plan
    if let some m := paired then lines := lines ++ m.cPrefix frame.place arg
    else
      let spans := if packed then plan.spans.map Span.paired else plan.spans
      let backward := reversed || descendingInput plan frame.admittedByteLoans
      for s in Span.endpoints spans do
        lines := lines.push (s.cClipPrefix arg (frame.extent s.view) (reverse := backward))
  return {lines, pairedMap := paired.isSome, move, reversed}

private def transfer (frame : LaneFrame p) (window : Window) (t : Loops.Lanes.Transfer) : String := Id.run do
  let address := fun (s : Span) lane => s.cAddress frame.base frame.arg lane
  let src := t.source
  let dst := t.destination
  let width := src.layout.bytes
  let mut lines := window.lines ++ #["  if (lane_count > 1) {", "    const uint64_t skip = lane_count - 1;"]
  if window.reversed then
    -- Both ranges are disjoint. The last copied lap starts at the lowest address.
    let first := some "(skip - 1)"
    lines := lines.push s!"    (memcpy)({address dst first}, {address src first}, (size_t)(skip * {width}));"
  else
    lines := lines.push s!"    vv_copy_ordered({address dst none}, {address src none}, (size_t)(skip * {width}), {width}, false);"
  lines := frame.advance lines "skip" "    "
  return block (lines.push "  }")

private def automaticScan (e : Emitter) (p : Plan e.proc) : Bool :=
  e.loops.policy.growthBytes.isNone && p.commitLanes.isNone &&
  p.body.stores.isEmpty && p.reductions.isEmpty

/-- Larger read-only groups skip long runs. After a failed test smaller
    groups narrow the scalar restart without publishing a partial lap. -/
private def bytePredicate (p : Plan proc) (s : Grouping) : Bool := Id.run do
  unless (s.batch matches .fixed _) && p.body.reads.size == 1 do return false
  let #[t] := s.tests | return false
  match t.left, t.right with
  | .literal _, v | v, .literal _ =>
    let some (.read src) := p.body.node? v | return false
    return src.unitByte
  | _, _ => return false

/-- A fixed batch commits only if every test passes. Even across a
    wrap, the distance between the first and last values of a linear
    term must fit their common upper bound in at least one direction. -/
private def cannotSpan (p : Plan q) (t : Test) : Bool := Id.run do
  let ⟨.le,v,.literal top,true⟩ := t | return false
  let some s := p.body.address? p.cursors 0 .u8 v | return false
  let d := (p.groupWidth-1).toUInt64 * s.scale.toUInt64
  return s.base.isNone && s.divisor == 1 && top < d && top < -d

/-- Keep the scalar loop when a fixed reduction cannot commit or
    when no incoming edge can enter an automatic byte scan. -/
def unreachable (e : Emitter) (p : Plan e.proc) (minimum : Nat) : Bool :=
  if !p.reductions.isEmpty then
    p.groupTests.any (cannotSpan p) &&
      match (grouping p e.slots).batch with
      | .fixed n => n == p.groupWidth
      | _ => false
  else
    minimum > 1 && automaticScan e p && !p.body.reads.isEmpty && p.body.reads.all (·.unitByte) &&
      (e.loops.upperOnEntry? p.header p.limit).any (· < minimum)

private def Group.direct (code : Group) (frame : LaneFrame p)
    (mask : Option (Nat × FlagFold)) (peel : Bool) (checks : List String) : Array String :=
  -- An empty rounded prefix skips every iteration and advances the cursors by zero.
  -- Keeping the count visible on both paths simplifies the scalar tail.
  let start := if code.periodicLoop && mask.isNone && !peel && checks.isEmpty then #["  {"] else
    let active := match mask with
      | some (bits,_) => s!"lane_count == {bits}"
      | none => if peel then "lane_count > 1" else "lane_count"
    let guards := String.intercalate " && " (active :: checks)
    #[s!"  if ({guards})" ++ " {"]
  let start := if peel then start.push "    --lane_count;" else start
  (frame.advance (start ++ code.lines) "lane_count").push "  }"

private def grouped? (e : Emitter) (frame : LaneFrame e.proc) (schedule : Grouping)
    (window : Window) (share branch : Bool) : Option String := do
  let plan := frame.plan
  let move := window.move
  let paired := window.pairedMap || (move matches some .paired)
  let mut lines := window.lines
  -- Fixed groups let GCC at -O2 vectorize a byte transform with literal operands.
  let schedule := if schedule.direct && move.isNone && plan.body.tests.isEmpty && plan.body.stores.size == 1 &&
      plan.body.reads.size == 1 && plan.spans.all (·.unitByte) && plan.body.terms.all (fun t =>
        t matches .read _ | .binary _ _ (.literal _) | .binary _ (.literal _) _) then
    { schedule with batch := .fixed plan.groupWidth } else schedule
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
    guard (cap < StoredWord.wordMax && frame.writes.any fun (slot,value) =>
      e.proc.occupiedAt plan.header slot && cap < plan.wordCap value)
    return cap
  -- A strided map establishes independence across laps over the clipped
  -- prefix. Capture the final wide words before an in-place store. Packed
  -- fields without a native integer width keep the ordinary final lap.
  let peel := wide?.isSome && !(plan.stridedMapCandidate &&
    plan.spans.all (fun s => [1,2,4,8].contains s.layout.bytes))
  let frame := if peel then {frame with writes := #[]} else if wide?.isNone then frame else
    {frame with writes := frame.writes.filter fun w => e.proc.occupiedAt plan.header w.1}
  -- A fitted map checks separation over the full prefix. Its integer
  -- operands stay valid from preflight through this group's writes.
  let mut schedule := schedule
  if effects.mayRefuse && plan.fittedMap && !plan.hasGather &&
      plan.reductions.isEmpty && move.isNone && !window.pairedMap && schedule.period.isNone then
    if effects.check == .beforeEffects && effects.observe.isEmpty && schedule.tests.isEmpty then
      schedule := { schedule with batch := .guarded }
    else if let some proof := plan.conversionPreflight? (plan.termsFor schedule.tests) frame.writes then
      schedule := { schedule with batch := .checked proof }
  let body? := renderGroup? frame schedule mask (paired := paired)
    (move := move) (wholeRows := plan.independentPlanes frame.admittedByteLoans ||
      (branch && plan.independentLaps frame.admittedByteLoans))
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
      (group? frame (schedule.replay lanes)).getD #["        break;"]
    if let some (target,packed) := PackedLanes.render? frame (e.admittedFP || check) replay effects.check share then
      -- Some casts require an explicit vector operation. On other
      -- targets fall through to the original checked loop.
      if body?.isNone then
        return block ((#["#if " ++ target] ++ lines ++ packed).push "#endif")
      fallback := !fitted
      lines := (lines.push ("#if " ++ target) ++ packed).push (if fallback then "#else" else "#endif")
  let group ← body?
  let body := group.lines
  if let some period := schedule.period then
    lines := lines.push s!"  lane_count -= lane_count % {period};"
  let controls := if plan.body.ambient then ["vv_ieee_ambient_lanes()"] else []
  let direct := fun (code : Group) =>
    let separate := if plan.stridedMapCandidate && !window.pairedMap then frame.separationTests else []
    code.direct frame mask peel (controls ++ separate)
  let bounded := fun (cap : String) =>
    s!"      const uint64_t lane_batch = lane_count < {cap} ? lane_count : {cap};"
  if let some cap := limit then
    lines := lines ++ #["  while (lane_count) {", bounded s!"UINT64_C({cap})"]
    lines := frame.advance (lines ++ body) "lane_batch" ++ #["      lane_count -= lane_batch;","  }"]
  else if fitted then
    let ordinary := Thunk.mk fun _ => Id.run do
      let output := lines ++ direct group
      if let .clipped (some bad) := plan.mapExtent then
        if !peel && schedule.period.isNone && mask.isNone && controls.isEmpty && frame.separationTests.isEmpty then
          return block (output.push s!"  if ({e.place plan.counter} < {e.arg plan.limit}) goto {Vive.C.label bad};")
      return block output
    if move.isNone && !window.pairedMap then
      if let some whole := wholeRow? e frame schedule ordinary then return block whole
    return ordinary.get
  else
    -- In a fitted lap every read precedes the stores. A single ordered
    -- window therefore preserves even a write into the next lap's input.
    let orderedStore := (schedule.batch matches .guarded) && plan.body.stores.size == 1
    let separate := if orderedStore then [] else frame.separationTests
    let staged := fun (batch : Batch) (body : Array String) (once : Bool) => Id.run do
      let checked := batch matches .checked _
      let full := s!"lane_count >= {batch.capacity}"
      let active := if checked then "lane_count" else full
      let guard := String.intercalate " && " ([full] ++ controls ++ separate)
      let mut group := #["  if (" ++ guard ++ ") {"]
      let repeat_ := !once && !(batch matches .guarded)
      if repeat_ then group := group.push (s!"    while ({active})" ++ " {")
      if checked then group := group.push (bounded batch.capacity)
      group := frame.advance (group ++ body) batch.extent
      unless batch matches .guarded do group := group.push s!"      lane_count -= {batch.extent};"
      if repeat_ then group := group.push "    }"
      return group.push "  }"
    if automaticScan e plan && bytePredicate plan schedule then
      -- A failing first probe breaks out of the whole scan.
      lines := lines.push "  do {"
      lines := lines ++ staged schedule.batch body true
      for width in [128,32,8] do
        let batch := Batch.fixed width
        lines := lines ++ staged batch (← group? frame {schedule with batch}) false
      lines := lines.push "  } while (0);"
    else lines := lines ++ staged schedule.batch body false
  if fallback then lines := lines.push "#endif"
  -- A total map needs no further checks inside its clipped range. For
  -- a tail, observe each value directly instead of staging a full group.
  if !effects.observe.isEmpty && !effects.mayRefuse && plan.fittedMap &&
      plan.reductions.isEmpty && plan.compactionWidth?.isNone then
    let tail := {schedule with batch := .fitted "lane_count"}
    if let some rest := renderGroup? frame tail mask
        (paired := paired) (move := move) (share := share) then
      lines := lines ++ direct rest
  return block lines

/-- Fit the streams before dispatch. After the chosen prefix the checked
    loop resumes at the first unprocessed lap. -/
private def ordered? (e : Emitter) (frame : LaneFrame e.proc)
    (groups : Thunk Grouping) (share branch : Bool) : Option String := do
  let plan := frame.plan
  if let .batch width fromZero := plan.mapExtent then
    return ← fixedBatch? e frame groups.get width fromZero share
  let window := clip e frame
  match plan.storedPrefix with
  | some .ordered =>
    -- Each lap must retire its carry before evaluating its successor.
    let body ← group? frame {groups.get with batch := .fitted "1"}
    let lap := frame.advance body "1" "    "
    return block (window.lines ++ #["  while (lane_count) {"] ++ lap ++ #["    --lane_count;","  }"])
  | some (.packed scan) =>
    let body ← PrefixLanes.render? frame scan
    return block (window.lines ++ body)
  | none =>
    if let some t := plan.bulkTransfer? window.move then return transfer frame window t
    grouped? e frame groups.get window share branch

/-- A native SIMD version uses only instructions enabled for the translation
    unit. Other targets still consume the checked, ordered lane schedule. -/
private def renderPlan (e : Emitter) (plan : Plan e.proc) (minimum := 0) (share := false) (branch := false) : String := Id.run do
  let groups := Thunk.mk fun _ => grouping plan e.slots
  let minimum := minimumCount plan groups minimum
  let covered := match plan.mapExtent with
    | .batch n _ => n
    | _ => 1
  let writes := plan.body.stores.toList.map (·.window.first.view)
  let streams := plan.body.requiredSpans.map (·.view)
  let views := streams ++ plan.tables.map Prod.fst ++
    plan.streams.choices.toList.map (·.alternative)
  let stable := e.separateDescriptors writes views
  let tests := if minimum ≤ covered && stable.isEmpty then [] else [enough e plan minimum]
  let tests := tests ++ plan.cGatherTests e.slots (fun i => e.storagePlace i) e.arg e.admittedByteLoans ++ stable
  let frame := e.laneFrame plan
  -- After separation, byte stores cannot change these addresses or lengths.
  -- A conditional input retains the binding selected by the lane plan.
  let cached := if stable.isEmpty then [] else streams.eraseDups.filter fun i =>
    !plan.selects i && (e.slots[i]!.ty matches .bytes | .mutbytes)
  let saved := fun i : Nat => s!"lane_saved{i}"
  let captures := cached.map fun i => s!"const {e.layout.ctype e.slots[i]!.ty} {saved i} = {frame.place i};\n"
  let frame := if cached.isEmpty then frame else
    {frame with place := fun i => if cached.contains i then saved i else frame.place i}
  let some orderedBody := ordered? e frame groups share branch | return "{}"
  let guardLength := fun (body : String) => if tests.isEmpty then body else
    "if (" ++ String.intercalate " && " tests ++ ") " ++ "{" ++ "\n" ++ body ++ "\n}"
  return guardLength (String.join captures ++ orderedBody)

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
