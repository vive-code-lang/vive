-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Cost.Inlining.Rebuild

/-! All 128 frames, 256 by-value slots, and 8192 input rows fit exactly.
    Label splitting and both return paths realize the upper bound on
    emitted rows. The word homes are reused by later calls. -/
open Vive

private def limitProgram : String := Id.run do
  let mut lines := #["proc main in - ok = err ="]
  for i in [0:126] do lines := lines.push s!"c{i}: call two 1 2 ?"
  lines := lines.push "last: call four 1 2 3 4 ?"
  for i in [0:7937] do lines := lines.push s!"l{i}: jump l{i+1}"
  lines := lines ++ #["l7937: return ok", "end",
    "proc two in val a:word val b:word ok = err =", "done: return ok", "end",
    "proc four in val a:word val b:word val c:word val d:word ok = err =", "done: return ok", "end"]
  return String.intercalate "\n" lines.toList

run_cmd
  let input ← IO.ofExcept (Source.parse limitProgram)
  let product ← IO.ofExcept (Surface.Export.produce {procedures := input.declarations,entry := "main"})
  let [frame] := product.declarations.toList | throwError "expected a single expanded frame"
  unless frame.body.size == ViveProofs.Cost.Inlining.maxRows && (Surface.Export.splitLocals frame).1.length == 4 do
    throwError "unexpected size of the expanded frame"
