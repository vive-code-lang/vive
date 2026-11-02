import Vive.Core.IdentityMap.Plan
import Vive.Core.LowWordPlan
import Vive.Core.StoredWordPlan
import Vive.Core.Native.Instructions

open Vive.C (Statement)

namespace Vive.Core.Native.CountedMap

open Instructions

/-- The preflight applies separately to input and output. Both the address
    multiplication and the full unaligned element fit the actual byte view. -/
theorem elementFits {i count width capacity : Nat} (inside : i < count)
    (fits : count ≤ capacity / width) : i * width + width ≤ capacity := by
  calc
    i * width + width = (i + 1) * width := (Nat.succ_mul i width).symm
    _ ≤ count * width := Nat.mul_le_mul_right _ inside
    _ ≤ capacity / width * width := Nat.mul_le_mul_right _ fits
    _ ≤ capacity := Nat.div_mul_le_self _ _

/-- Keep the scalar CFG for unmatched shapes and ranges. Inside the counted
    loop the same checked mapper runs once between each read and write. -/
def render? (p : Checked) (e : Emitter) (plans : List (List Nat))
    (mode : Optimizer.Body) :
    Option (Nat × Statement) := do
  let selection ← e.countedMap
  let spec := selection.spec
  let head := selection.head
  let b := selection.body
  let call := selection.call
  let invoke ← (emitOp p e plans call.pc call.op call.success call.refusal mode).toOption
  let src := e.place b.source
  let dst := e.place b.dest
  let read := e.place b.read
  let written := e.place b.written
  let length := e.place b.length
  let iw := spec.input.bytes
  let ow := spec.output.bytes
  let capture := e.place (b.dest+1)
  let limit := s!"UINT64_C({spec.output.maxValue.toNat})"
  let tests := [s!"{read} == 0", s!"{written} == 0", s!"{length} == {src}.len",
    s!"{length} % {iw} == 0", s!"{length} / {iw} <= {dst}.len / {ow}"] ++
    (if selection.guardCapture then [s!"{capture} <= {limit}"] else [])
  let sample := e.place call.sample
  let store := label head ++ "_map_store"
  let header := ["if (" ++ String.intercalate " && " tests ++ ") {",
    s!"  const size_t elements = (size_t){length} / {iw};",
    "  for (size_t i = 0; i < elements; ++i) {", "    {"] ++
    readElement spec.input (s!"{src}.data + i * {iw}") ++
    [s!"    {sample} = value;", "    }", s!"    {e.place call.argument} = {capture};"]
  -- The capture guard establishes the second input bound used by resultBound.
  -- The mapper still runs before every store, and its refusal still leaves the loop.
  let checked : Statement := if selection.guardCapture then "" else match oversizedElement spec.output with
    | none => ""
    | some test => "if (" ++ test ++ ") " ++ go call.oversized ++ "\n"
  let tail := writeElement spec.output (s!"{dst}.data + i * {ow}") ++
    ["    }", "  }", s!"  {read} = {length};", s!"  {written} = elements * {ow};"]
  let fast := Statement.text (String.intercalate "\n" header ++ "\n") ++
    invoke.retarget (label call.success) store ++ "\n" ++ Statement.mark store ++
    (" {\n    const uint64_t value = " ++ sample ++ ";\n") ++ checked ++
    (String.intercalate "\n" tail ++ "\n  ") ++ go b.finish ++ "\n}\n"
  return (head,fast)

end Vive.Core.Native.CountedMap
