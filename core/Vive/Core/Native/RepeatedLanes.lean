-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Native.LoopLanes
import Vive.Core.Optimize.Loops.Lanes.Pitched

namespace Vive.Core.Native.RepeatedLanes

open Vive.C (Statement)
open Loops.Lanes

private def steps (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (header : Nat) (path : Array (Nat × Op × Nat × Nat)) : Result Statement := do
  let mut body := Statement.text ""
  for (pc,op,yes,no) in path do
    let next := s!"repeat{header}_{pc}"
    let step ← Instructions.emitOp e cleanups pc op yes no mode
    body := body ++ "\n" ++ step.retarget (C.label yes) next ++ "\n" ++ Statement.mark next ++ ";"
  return body

/-- With a complete rectangle, every row has the same number of cells
    and the same source/destination separation. The original row order
    permits later rows to observe earlier stores. -/
def pitched (e : Emitter) (plan : Plan e.proc) (m : PitchedMap plan)
    (cleanups : List (List Nat)) (mode : Optimizer.Body) (minimum : Nat) : Result Statement := do
  let writes := plan.writebacks.filter fun (slot, _) => !e.discardedDivResults.contains slot
  let some group := LoopLanes.group? e plan writes "columns" (paired := true) (wholeRows := true) | return ""
  let row := e.place m.row
  let dst := m.pair.dst
  let extent := s!"(uint64_t){e.place dst.view}.len"
  let bytes := fun (s : Span) => s!"columns * UINT64_C({s.scale})"
  let widest := m.pair.spans.foldl (fun n s => max n s.scale) dst.scale
  let output := e.arg m.out
  let mut fits := #[s!"columns <= {extent} / UINT64_C({widest})"]
  let mut apart := #[]
  for ⟨s,h⟩ in m.pair.spans.attach do
    let start := m.origin s h
    let first := e.arg start
    fits := fits.push s!"vv_byte_windows_fit({extent}, {first}, {bytes s}, pitch, rows)"
    if start != m.out then
      let same := if s.sameStep dst then s!"{first} == {output} || " else ""
      apart := apart.push s!"({same}{first} >= {output} + {bytes dst} || {output} >= {first} + {bytes s})"
  let preamble := #[s!"if ({row} < {e.arg m.rows} && {e.arg plan.limit} >= UINT64_C({max 1 minimum})) " ++ "{",
    s!"  const uint64_t rows = {e.arg m.rows}, columns = {e.arg plan.limit}, pitch = {e.arg m.pitch};",
    "  if (" ++ String.intercalate " &&\n      " (fits ++ apart).toList ++ ") {",
    s!"    for (; {row} < rows; ++{row}) " ++ "{"]
  let setup ← steps e cleanups mode plan.header m.setup
  let mut lines := group
  for i in plan.cursors do lines := lines.push s!"      {e.place i} += columns;"
  return Statement.text (String.intercalate "\n" preamble.toList) ++ setup ++
    "\n" ++ Statement.text (String.intercalate "\n" lines.toList) ++
    "\n    }\n    " ++ Statement.jump (C.label m.exit) ++ "\n  }\n}\n"

/-- A single full group updates the same bytes on every visit. Execute the
    existing group on a private copy and commit it before the next word
    instruction. Recheck all input spans at each visit: a short row resumes
    at the ordinary entry with every earlier store and writeback intact. -/
def render (e : Emitter) (plan : Plan e.proc) (cleanups : List (List Nat))
    (mode : Optimizer.Body) (minimum : Nat) : Result Statement := do
  unless plan.fittedMap && plan.reductions.isEmpty && plan.body.terms.any Term.binary32 &&
      !plan.body.ambient && plan.body.directBinary &&
      !plan.body.terms.any (fun t => t matches .gather ..) do return ""
  let some (dst,_) := plan.body.singleStore? | return ""
  unless dst.contiguous && dst.base.isNone && dst.offset == 0 && dst.cursor == plan.counter &&
      plan.body.reads.contains dst && plan.body.reads.all (fun s => s.view != dst.view || s == dst) &&
      (plan.separationRules e.admittedByteLoans).all (fun (s,rule) =>
        s == dst || rule matches .disjointViews | .admittedLoans) do return ""
  let some path := plan.returnPath? | return ""
  let dest := e.place dst.view
  let place := fun i => if i == dst.view then "tile" else e.place i
  let writes := plan.writebacks.filter fun (slot, _) => !e.discardedDivResults.contains slot
  let some scalar := LoopLanes.group? e plan writes "VV_IEEE_GROUP" none place | return ""
  let some (target,packed) := PackedLanes.group? plan writes place e.arg (fun () => scalar) | return ""
  let whole := s!"{e.arg (.reg plan.counter)} == 0 && {e.arg plan.limit} == VV_IEEE_GROUP"
  let bytes := s!"VV_IEEE_GROUP * {dst.layout.bytes}"
  let mut lines := #[s!"if ({whole} && VV_IEEE_GROUP >= {minimum} && {dest}.len >= {bytes} && vv_ieee_admitted()) " ++ "{",
    s!"  uint8_t carry[{bytes}];",
    "  vv_mutbytes tile = {carry, " ++ dest ++ ".len};",
    s!"  (memcpy)(carry, {dest}.data, sizeof carry);",
    "  for (;;) {", s!"    if (!({whole})) break;",
    "    uint64_t lane_count = VV_IEEE_GROUP;"]
  for span in plan.spans do
    lines := lines.push (span.cClipPrefix e.arg (e.place span.view ++ ".len"))
  lines := lines ++ #["    if (lane_count != VV_IEEE_GROUP) break;", "#if " ++ target] ++
    packed ++ #["#else"] ++ scalar ++ #["#endif", s!"    (memcpy)({dest}.data, carry, sizeof carry);"]
  for c in plan.cursors do lines := lines.push s!"    {e.place c} += VV_IEEE_GROUP;"
  let body := Statement.text (String.intercalate "\n" lines.toList)
  return body ++ (← steps e cleanups mode plan.header path) ++ "\n  }\n}\n"

end Vive.Core.Native.RepeatedLanes
