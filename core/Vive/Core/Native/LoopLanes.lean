-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.PackedLanes
import Vive.Core.Native.SignedLanes
import Vive.Core.Native.Scalar
import Vive.Core.CByteIO
import Vive.C.Word

namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

private def partialBits (plan : Plan p) (r : Reduction) (fitted : Bool) :=
  let cap := r.upper plan
  match r.op with
  | .xor => storageBits cap
  | .add =>
    let bits := storageBits (cap * plan.groupWidth)
    if fitted then max 32 bits else bits

/-- Clip to the physical byte streams, then run their selected transfer, map
or validation groups. The source header resumes at the first unprocessed lap. -/
private def ordered (plan : Plan p) (place : Nat → String) (arg : Arg → String) (admittedByteLoans := false) (namePrefix := "") : String := Id.run do
  let groupWidth := plan.groupWidth
  let idx := arg (.reg plan.counter)
  let stop := arg plan.limit
  let extent := fun view => s!"(uint64_t){place view}.len"
  let mut lines : Array String := #["{", s!"  uint64_t lane_count = {idx} < {stop} ? {stop} - {idx} : 0;"]
  for span in plan.spans do
    lines := lines.push (span.cClipPrefix arg (extent span.view))
  if let some transfer := plan.transfer then
    let address := fun (s : Span) => s!"{place s.view}.data + {s.indexExpr arg}"
    let width := transfer.source.layout.bytes
    lines := lines ++ #["  if (lane_count > 1) {", "    const uint64_t skip = lane_count - 1;",
      s!"    vv_copy_ordered({address transfer.destination}, {address transfer.source}, (size_t)(skip * {width}), {width}, false);"]
    for i in plan.cursors do lines := lines.push s!"    {place i} += skip;"
    return String.intercalate "\n" (lines ++ #["  }", "}"]).toList
  let narrow := SignedLanes.ranges? plan
  let exprs : Syntax := {
    word := arg, binary := fun op x y => C.binary op ("(uint64_t)(" ++ x ++ ")") ("(uint64_t)(" ++ y ++ ")") namePrefix, compare := C.compare,
    choose := fun c x y => s!"{c} ? {x} : {y}",
    narrow := fun width x => s!"(uint{width}_t)({x})",
    read := fun layout view i => if layout == .u8 then s!"(uint64_t){place view}.data[{i}]"
      else readValue layout s!"({place view}.data + {i})",
    scalar := scalarExpression id id,
    extent, term := SignedLanes.word narrow }
  let fitted := plan.fittedMap || plan.fittedReduction
  let limit := if fitted then (plan.reductions.toList.filterMap fun r =>
      r.lapLimit? plan (partialBits plan r true)).min? else none
  let count := if limit.isSome then "lane_batch" else if fitted then "lane_count" else toString groupWidth
  if let some cap := limit then
    lines := lines ++ #["  while (lane_count) {",
      s!"      const uint64_t lane_batch = lane_count < UINT64_C({cap}) ? lane_count : UINT64_C({cap});"]
  else if fitted then
    let separate := if plan.stridedMapCandidate then
      plan.body.store.toList.flatMap fun (out,_) => plan.cSeparationTests out "lane_count" place arg admittedByteLoans
      else []
    let guards := String.intercalate " && " ("lane_count" :: separate)
    lines := lines.push (s!"  if ({guards})" ++ " {")
  else
    let mut guard := s!"lane_count >= {groupWidth}"
    if let some (out,_) := plan.body.store then
      let dst := place out.view ++ ".data + " ++ exprs.index out none
      for span in plan.body.reads.toList.eraseDups do
        unless plan.needsSeparation span.view admittedByteLoans do continue
        let src := place span.view ++ ".data + " ++ exprs.index span none
        -- Unit streams keep their relative displacement across groups. A
        -- strided or subsampled stream needs separation over the whole prefix.
        let unit := span.unitByte && out.unitByte
        let count := if unit then toString groupWidth else "lane_count"
        let apart := s!"!vv_byte_ranges_overlap({src}, {span.envelopeExpr arg count}, {dst}, {out.envelopeExpr arg count})"
        if !unit || plan.body.readsAfterStore then guard := guard ++ " && " ++ apart
        else if span != out then guard := guard ++ s!" && (({src}) == ({dst}) || {apart})"
    lines := lines ++ #["  if (" ++ guard ++ ") {", s!"    while (lane_count >= {groupWidth})" ++ " {"]
  if let some (span,_) := plan.body.store then
    unless fitted do lines := lines.push s!"      uint8_t lane_bytes[{groupWidth * span.layout.bytes}];"
  let validating := !fitted && !plan.body.tests.isEmpty
  if validating then lines := lines.push "      uint8_t lane_ok = 1;"
  for (i,_) in plan.writebacks do lines := lines ++ #[s!"      uint64_t last{i} = 0;"]
  for r in plan.reductions do lines := lines.push s!"      uint{partialBits plan r fitted}_t part{r.slot} = 0;"
  if plan.stridedMapCandidate then
    lines := lines ++ #["#ifdef __clang__", "#pragma clang loop vectorize(assume_safety)", "#endif"]
  lines := lines.push (s!"      for (uint64_t lane = 0; lane < {count}; ++lane)" ++ " {")
  let used := plan.usedTerms validating
  let bounds := plan.wordBounds.get
  for (node,i) in plan.body.terms.toList.zipIdx do
    if used[i]! then
      lines := lines.push (SignedLanes.bind narrow exprs plan bounds i node)
  if validating then
    for t in plan.body.tests do lines := lines.push s!"        lane_ok &= (uint8_t){exprs.test plan bounds t};"
  if let some (span,v) := plan.body.store then
    let out := exprs.value plan v
    if span.layout == .u8 then
      let dst := if fitted then s!"{place span.view}.data[{exprs.index span (some "lane")}]" else "lane_bytes[lane]"
      lines := lines.push s!"        {dst} = (uint8_t){out};"
    else
      let dst := if fitted then s!"{place span.view}.data + {exprs.index span (some "lane")}"
        else s!"lane_bytes + lane * {span.layout.bytes}"
      lines := lines ++ #[s!"        const uint64_t value = {out};"] ++ (writeElement span.layout dst).toArray
  for r in plan.reductions do
    lines := lines ++ #[s!"        part{r.slot} = {C.binary r.op.binary (s!"part{r.slot}") (exprs.value plan r.value)};"]
  for (i,v) in plan.writebacks do lines := lines ++ #[s!"        last{i} = {exprs.value plan v};"]
  lines := lines ++ #["      }"]
  if validating then lines := lines.push "      if (!lane_ok) break;"
  unless fitted do
    if let some (span,_) := plan.body.store then
      if span.contiguous then
        lines := lines.push s!"      (memcpy)({place span.view}.data + {exprs.index span none}, lane_bytes, sizeof lane_bytes);"
      else
        lines := lines ++ #[s!"      for (uint64_t lane = 0; lane < {groupWidth}; ++lane)",
          s!"        (memcpy)({place span.view}.data + {exprs.index span (some "lane")}, lane_bytes + lane * {span.layout.bytes}, {span.layout.bytes});"]
  for (i,_) in plan.writebacks do lines := lines ++ #[s!"      {place i} = last{i};"]
  for r in plan.reductions do
    lines := lines ++ #[s!"      {place r.slot} = {C.binary r.op.binary (arg (.reg r.slot)) (s!"part{r.slot}")};"]
  for i in plan.cursors do lines := lines.push s!"      {place i} += {count};"
  if limit.isSome then lines := lines.push "      lane_count -= lane_batch;"
  else unless fitted do lines := lines ++ #[s!"      lane_count -= {groupWidth};", "    }"]
  return String.intercalate "\n" (lines ++ #["  }", "}"]).toList

/-- A native SIMD version uses only instructions enabled for the translation
    unit. Other targets still consume the checked, ordered lane schedule. -/
def render (plan : Plan p) (place : Nat → String) (arg : Arg → String)
    (admittedByteLoans := false) (namePrefix := "") (minimum := 0) : String := Id.run do
  let orderedBody := ordered plan place arg admittedByteLoans namePrefix
  let start := place plan.counter
  let stop := arg plan.limit
  let guardLength := fun (body : String) => if minimum ≤ 1 then body else
    s!"if ({start} < {stop} && {stop} - {start} >= UINT64_C({minimum})) " ++ "{" ++ "\n" ++ body ++ "\n}"
  return guardLength <| if plan.hasFloat then
    match PackedLanes.render? plan place arg admittedByteLoans with
    | some (target,packed) => String.intercalate "\n" ["{", "#if " ++ target, packed, "#else", orderedBody, "#endif", "}"]
    | none => orderedBody
  else orderedBody

end Vive.Core.Native.LoopLanes
