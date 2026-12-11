-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.Inputs

namespace WordClock
open Vive.Core

@[noinline] private def count (prepare : CheckedProc → CheckedProc) (p : CheckedProc) (inputs : InputPlan) : Nat :=
  (Optimizer.constants (prepare p) inputs).code.foldl (init := 0) fun n ins =>
    if ins matches .step (.cmp ..) .. then n + 1 else n

def run (prepare : CheckedProc → CheckedProc) (args : List String) : IO Unit := do
  let [path, name, loops] := args | throw (IO.userError "expected PATH PROCEDURE ROUNDS")
  let some rounds := loops.toNat? | throw (IO.userError loops)
  let graph ← Vive.Compiler.load path
  let proc ← IO.ofExcept (graph.entry name)
  let inputs := InputPlan.analyze graph
  let input ← IO.mkRef proc
  let mut comparisons := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do comparisons := comparisons + count prepare (← input.get) inputs
  IO.println s!"{(← IO.monoNanosNow)-start} {comparisons}"

end WordClock
