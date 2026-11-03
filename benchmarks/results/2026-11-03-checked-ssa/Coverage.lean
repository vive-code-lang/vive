-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Optimize.Constants
import Vive.Core.Difference.Plan
open Vive.Core

def main (paths : List String) : IO Unit := do
  for path in paths do
    let graph ← try Vive.Compiler.load path catch _ =>
      IO.println s!"SKIP\t{path}"; continue
    IO.println s!"LOAD\t{path}"
    let inputs := InputPlan.analyze graph
    for q in graph.procs do
      let p := Optimizer.constants q inputs
      let plan := GapPlan.planAccesses p
      for h : pc in [:p.code.size] do
        if let some u := GapPlan.access pc p.code[pc] then
          IO.println s!"{path}\t{p.decl.name}\t{pc}\t{(plan.proveGap pc u.high u.low u.width).toNat}"
