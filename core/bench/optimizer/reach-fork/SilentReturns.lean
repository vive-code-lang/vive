import Vive.Analysis.SilentReturns
open Vive.Analysis.SilentReturns

def main : IO Unit := do
  let n := 16384
  let chain (terminal : Action) : Graph := fun (id,pc) =>
    if id == n then some terminal else if pc == 0 then some (.jump 1) else some (.tail (id+1))
  let finite := entries (n+1) (chain (.ret false))
  let cycle := entries (n+1) (chain (.tail 0))
  let jumps : Graph := fun (_,pc) => if pc == n then some (.ret true) else some (.jump (pc+1))
  unless finite.size == n+1 && finite.all (· == some false) &&
      cycle.size == n+1 && cycle.all Option.isNone && entries 1 jumps == #[some true] do
    throw (IO.userError "incorrect finite or cyclic silent fork outcome")
  IO.println s!"{finite.size} finite entries, {cycle.size} cyclic entries and a {n}-jump procedure"
