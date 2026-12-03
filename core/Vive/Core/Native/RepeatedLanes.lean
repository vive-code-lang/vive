-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Native.LoopLanes

namespace Vive.Core.Native.RepeatedLanes

open Vive.C (Statement)
open Loops.Lanes

/-- Follow the successful word-only path from the inner exit back to its
    header. No descriptor, memory or FP control can change on this path.
    Side exits keep their original targets. -/
private def returnPath? (plan : Plan p) : Option (Array (Nat × Op × Nat × Nat)) := do
  let .step (.cmp .lt (.reg index) stop) _ done ← p.code[plan.header]? | none
  guard (index == plan.counter && stop == plan.limit)
  let mut pc := done
  let mut steps := #[]
  let mut seen : Std.HashSet Nat := {}
  for _ in [:p.code.size] do
    if pc == plan.header then return steps
    guard (!seen.contains pc)
    seen := seen.insert pc
    match ← p.code[pc]? with
    | .jump next => pc := next
    | .step op yes no =>
      guard (op matches .set .. | .bin .. | .cmp ..)
      steps := steps.push (pc,op,yes,no)
      pc := yes
    | _ => return ← none
  none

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
  let some path := returnPath? plan | return ""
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
  let mut body := Statement.text (String.intercalate "\n" lines.toList)
  for (pc,op,yes,no) in path do
    let next := s!"repeat{plan.header}_{pc}"
    let step ← Instructions.emitOp e cleanups pc op yes no mode
    body := body ++ "\n" ++ step.retarget (C.label yes) next ++ "\n" ++ Statement.mark next ++ ";"
  return body ++ "\n  }\n}\n"

end Vive.Core.Native.RepeatedLanes
