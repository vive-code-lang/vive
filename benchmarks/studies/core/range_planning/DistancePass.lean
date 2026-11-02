import Vive.Compiler.Load
import Vive.Core.RemainingPlan

open Vive.Core

@[noinline] private def count (proc : CheckedProc) := (Remaining.analyze proc).length

def main (args : List String) : IO Unit := do
  let [path, name, loops] := args | throw (IO.userError "expected PATH PROCEDURE ROUNDS")
  let some rounds := loops.toNat? | throw (IO.userError loops)
  let graph ← Vive.Compiler.load path
  let some proc := graph.findProc? name | throw (IO.userError name)
  let input ← IO.mkRef proc
  let mut witnesses := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    witnesses := witnesses + count (← input.get)
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{elapsed} {witnesses}"
