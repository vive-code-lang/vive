import Vive.Compiler.Load
import Vive.Core.Optimize.Pipeline

open Vive.Core

/-- A proven caller edge and equality facts inside its callee fold in the
    optimizer that supplies native lowering. The unknown choice stays live. -/
def main : IO Unit := do
  let graph ← Vive.Compiler.load "bench/optimizer/constants/control.vive"
  let source ← IO.ofExcept (graph.entry "main")
  let edge := source.code.toList.zipIdx.findSome? fun (ins,pc) =>
    match ins with
    | .step (.cmp .eq ..) yes no => some (pc,yes,no)
    | _ => none
  let some (pc,yes,no) := edge | throw (IO.userError "missing equality in control")
  let plan ← IO.ofExcept (Optimizer.run graph "main")
  let caller ← IO.ofExcept (plan.graph.entry "main")
  let mask ← IO.ofExcept caller.reachableMask
  let some (.jump target) := caller.code[pc]? | throw (IO.userError "comparison was retained")
  unless target == yes && !mask[no]! do throw (IO.userError "dead arm is reachable")
  let adjust ← IO.ofExcept (plan.graph.entry "adjust")
  for expected in ([8,10] : List UInt64) do
    unless adjust.code.any (fun | .step (.set _ (.lit n)) .. => n == expected | _ => false) do
      throw (IO.userError s!"adjust did not fold its equality to {expected}")
