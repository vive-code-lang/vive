import Vive.Core.Difference.Plan
import Vive.Core.RemainingPlan
import Vive.Core.Optimize.Constants
import Vive.Compiler.Load
open Vive.Core
def main (paths : List String) : IO Unit := do
  let mut counts := (0,0,0,0)
  for path in paths do
    let graph ← try Vive.Compiler.load path catch e =>
      IO.println s!"SKIP {path}: {e}"; continue
    let retained := InputPlan.analyze graph
    for original in graph.procs do
      let p := Optimizer.constants original retained
      let old := Remaining.analyze p
      let new := GapPlan.planAccesses p
      for (ins,pc) in p.code.toList.zipIdx do
        if let some u := GapPlan.access pc ins then
          let some a := Optimizer.Access.atInstr ins | continue
          let had := old.admits pc a.owner a.index a.width
          let has := new.proveGap pc u.high u.low u.width
          if had && !has then IO.println s!"LOST {path} {p.decl.name} {pc}"
          if has && !had then IO.println s!"GAIN {path} {p.decl.name} {pc}"
          counts := (counts.1+1,counts.2.1+had.toNat,counts.2.2.1+has.toNat,counts.2.2.2+(had && !has).toNat)
  IO.println s!"sites, old, new, lost: {counts}"
