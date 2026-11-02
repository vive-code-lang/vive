import Vive.Core.Check
import Vive.Core.RangeBounds
import Vive.Frontend

open Vive.Core

@[noinline] private def score (p : CheckedProc) : Nat :=
  let plan := Range.select p
  plan.known.length + 17 * plan.guarded.length

def main (args : List String) : IO Unit := do
  let [path, name, loops] := args | throw <| IO.userError "expected PATH ENTRY ROUNDS"
  let some rounds := loops.toNat? | throw <| IO.userError "invalid rounds"
  let source ← ((·.program) <$> Vive.Frontend.load path)
  let .ok checked := check source | throw <| IO.userError "source failed typechecking"
  let procs := checked.procs.filter fun p => name == "*" || p.decl.name == name
  if procs.isEmpty then throw <| IO.userError "no matching procedure"
  let inputs ← IO.mkRef procs
  let mut count := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    for proc in ← inputs.get do
      count := count + score proc
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{elapsed} {count} {rounds} {procs.length}"
