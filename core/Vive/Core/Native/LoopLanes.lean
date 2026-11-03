-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.C.Word

namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

private def partialBits (plan : Plan p) (r : Reduction) (fitted : Bool) :=
  let cap := r.upper plan
  match r.op with
  | .xor => storageBits cap
  | .add =>
    let bits := storageBits (cap * groupWidth)
    if fitted then max 32 bits else bits

/-- Emit a fixed-width pure validation loop and a separate commit. Source
and destination spans use real backing addresses. The original header follows
this fragment with the complete state of the first uncommitted iteration. -/
def render (plan : Plan p) (place : Nat → String) (arg : Arg → String) (admittedByteLoans := false) : String := Id.run do
  let exprs : Syntax := {
    word := arg, binary := fun op x y => C.binary op ("(uint64_t)(" ++ x ++ ")") ("(uint64_t)(" ++ y ++ ")"), compare := C.compare,
    choose := fun c x y => s!"{c} ? {x} : {y}",
    narrow := fun width x => s!"(uint{width}_t)({x})",
    read := fun view i => s!"(uint64_t){place view}.data[{i}]",
    extent := fun view => s!"(uint64_t){place view}.len" }
  let idx := arg (.reg plan.counter)
  let stop := arg plan.limit
  let mut lines : Array String := #["{", s!"  uint64_t lane_count = {idx} < {stop} ? {stop} - {idx} : 0;"]
  for span in plan.spans do
    let size := exprs.extent span.view
    let cursor := arg (.reg span.cursor)
    let off := arg (.lit span.offset.toUInt64)
    let distance := s!"({size} - {cursor})"
    let fits := if span.offset == 0 then s!"{cursor} <= {size}" else s!"{cursor} <= {size} && {off} <= {distance}"
    lines := lines ++ #["  {",s!"    const uint64_t available = {fits} ? {distance} - {off} : 0;",
      "    if (lane_count > available) lane_count = available;", "  }"]
  let fitted := plan.fittedMap || plan.fittedReduction
  let limit := if fitted then (plan.reductions.toList.filterMap fun r =>
      r.lapLimit? plan (partialBits plan r true)).min? else none
  let count := if limit.isSome then "lane_batch" else if fitted then "lane_count" else toString groupWidth
  if let some cap := limit then
    lines := lines ++ #["  while (lane_count) {",
      s!"      const uint64_t lane_batch = lane_count < UINT64_C({cap}) ? lane_count : UINT64_C({cap});"]
  else if fitted then lines := lines.push "  if (lane_count) {"
  else
    let mut guard := s!"lane_count >= {groupWidth}"
    if let some (out,_) := plan.body.store then
      let dst := place out.view ++ ".data + " ++ exprs.index out none
      for span in plan.body.reads.toList.eraseDups do
        unless plan.needsSeparation span.view admittedByteLoans do continue
        let src := place span.view ++ ".data + " ++ exprs.index span none
        -- The snapshot covers one group. Earlier groups' writes are visible
        -- to all reads in the next group, including an overlapping LZ match.
        let apart := s!"!vv_byte_ranges_overlap({src}, {groupWidth}, {dst}, {groupWidth})"
        if plan.body.readsAfterStore then guard := guard ++ " && " ++ apart
        else if span != out then guard := guard ++ s!" && (({src}) == ({dst}) || {apart})"
    lines := lines ++ #["  if (" ++ guard ++ ") {", s!"    while (lane_count >= {groupWidth})" ++ " {"]
  if plan.body.store.isSome && !fitted then lines := lines.push s!"      uint8_t lane_bytes[{groupWidth}];"
  let validating := !fitted && !plan.body.tests.isEmpty
  if validating then lines := lines.push "      uint8_t lane_ok = 1;"
  for (i,_) in plan.writebacks do lines := lines ++ #[s!"      uint64_t last{i} = 0;"]
  for r in plan.reductions do lines := lines.push s!"      uint{partialBits plan r fitted}_t part{r.slot} = 0;"
  lines := lines.push (s!"      for (uint64_t lane = 0; lane < {count}; ++lane)" ++ " {")
  let used := plan.usedTerms validating
  let bounds := plan.wordBounds.get
  for (node,i) in plan.body.terms.toList.zipIdx do
    if used[i]! then
      let width := storageBits (StoredWord.decode bounds[i]!)
      lines := lines ++ #[s!"        const uint{width}_t lv{i} = {exprs.expression plan bounds node};"]
  if validating then
    for t in plan.body.tests do lines := lines.push s!"        lane_ok &= (uint8_t){exprs.test plan bounds t};"
  if let some (span,v) := plan.body.store then
    let dst := if fitted then s!"{place span.view}.data[{exprs.index span (some "lane")}]" else "lane_bytes[lane]"
    lines := lines.push s!"        {dst} = (uint8_t){exprs.value plan v};"
  for r in plan.reductions do
    lines := lines ++ #[s!"        part{r.slot} = {C.binary r.op.binary (s!"part{r.slot}") (exprs.value plan r.value)};"]
  for (i,v) in plan.writebacks do lines := lines ++ #[s!"        last{i} = {exprs.value plan v};"]
  lines := lines ++ #["      }"]
  if validating then lines := lines.push "      if (!lane_ok) break;"
  unless fitted do
    if let some (span,_) := plan.body.store then
      lines := lines.push s!"      (memcpy)({place span.view}.data + {exprs.index span none}, lane_bytes, sizeof lane_bytes);"
  for (i,_) in plan.writebacks do lines := lines ++ #[s!"      {place i} = last{i};"]
  for r in plan.reductions do
    lines := lines ++ #[s!"      {place r.slot} = {C.binary r.op.binary (arg (.reg r.slot)) (s!"part{r.slot}")};"]
  for i in plan.cursors do lines := lines.push s!"      {place i} += {count};"
  if limit.isSome then lines := lines.push "      lane_count -= lane_batch;"
  else unless fitted do lines := lines ++ #[s!"      lane_count -= {groupWidth};", "    }"]
  return String.intercalate "\n" (lines ++ #["  }", "}"]).toList

end Vive.Core.Native.LoopLanes
