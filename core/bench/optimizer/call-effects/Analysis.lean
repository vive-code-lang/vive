import Vive.SourceFiles
import Vive.Optimize.ForwardLoads

open Vive

/-- Check the same guard and value decisions consumed by native lowering. -/
private def check (path proc : String) (expected : List (Bool × Option System.Arg)) : IO Unit := do
  let checked ← IO.ofExcept (LowLevel.compileDocument (← readSource path))
  let some f := checked.core[checked.names.idxOf proc]? | throw (IO.userError s!"missing {proc}")
  let call := f.blocks.findIdx fun (_, stmt) => match stmt with | .call .. => true | _ => false
  let bounded := Optimize.Bounds.analyze f
  let forwarded := Optimize.ForwardLoads.analyze f
  let actual := f.blocks.zipIdx.filterMap fun ((_, stmt), pc) =>
    match stmt with
    | .prim (.inl (.system (.load ..))) .. =>
      if pc > call then some (bounded[pc]!, forwarded[pc]!) else none
    | _ => none
  unless actual == expected do
    throw (IO.userError s!"{proc} post-call loads: got {repr actual}, expected {repr expected}")

def main : IO Unit := do
  -- Each pair is (known in bounds, replacement value). Only the first
  -- program retains its owner, index and result register across the call.
  check "bench/optimizer/call-effects/histogram.vive" "walk" [(true, some (.reg 8))]
  check "bench/optimizer/call-effects/invalidation.vive" "exercise" [(true, none), (false, none)]
  check "bench/optimizer/differential/replace.vive" "main" [(false, none)]
