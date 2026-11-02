import Vive.Compiler.Load
import Vive.Core.Optimize.Constants

open Vive.Core

@[noinline] private def count (p : CheckedProc) (inputs : InputPlan) : Nat :=
  (Optimizer.constants p inputs).code.foldl (init := 0) fun n ins =>
    if ins matches .step (.cmp ..) .. then n + 1 else n

def main (args : List String) : IO Unit := do
  let [path, name, loops] := args | throw (IO.userError "expected PATH PROCEDURE ROUNDS")
  let some rounds := loops.toNat? | throw (IO.userError loops)
  let graph ← Vive.Compiler.load path
  let some proc := graph.findProc? name | throw (IO.userError name)
  let inputs := InputPlan.analyze graph
  let input ← IO.mkRef proc
  let mut comparisons := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    comparisons := comparisons + count (← input.get) inputs
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{elapsed} {comparisons}"
