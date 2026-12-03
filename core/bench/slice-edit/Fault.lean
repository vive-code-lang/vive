import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected resident fault source")
  let p ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry p "fault_case")
  for sparse in [0,1] do
    for (i, expected, abrupt) in [(0, some 1, false), (1, none, true), (8, some 0, false),
        (2, some (if sparse == 0 then 1 else 0), false)] do
      let (r,_) ← IO.ofExcept (entry.runObserved [.word sparse,.word i] 100000)
      unless r.ok == !abrupt && r.fault.isSome == abrupt && r.word == expected &&
          r.elementsHeld == 0 && r.ownersCreated == 4 && r.ownersReleased.size == 4 do
        throw (IO.userError s!"resident fault {i}: {repr r}")
      IO.println s!"{i} {r.ok} {r.word} {r.ownersReleased.size}"
