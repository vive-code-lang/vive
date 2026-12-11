import GapObserver
import Vive.Compiler.Load
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.Inputs

open Vive.Core

def main (args : List String) : IO Unit := do
  let [path, name, loops] := args | throw (IO.userError "expected PATH PROCEDURE ROUNDS")
  let some rounds := loops.toNat? | throw (IO.userError loops)
  let graph ← Vive.Compiler.load path
  let some proc := graph.findProc? name | throw (IO.userError name)
  let input ← IO.mkRef (Optimizer.constants proc (InputPlan.analyze graph))
  let (pcs,edges,visits) := observeGaps (← input.get)
  let mut proved := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    proved := proved + (observeGaps (← input.get)).1.length
  let elapsed := (← IO.monoNanosNow) - start
  let sites := if pcs.isEmpty then "-" else String.intercalate "," (pcs.map toString)
  IO.println s!"{elapsed} {proved} {edges} {visits} {sites}"
