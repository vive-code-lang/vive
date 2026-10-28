import Vive.Optimize.SilentReturns
open Vive Language Optimize.SilentReturns

def main : IO Unit := do
  let n := 16384
  let links : Image Unit Unit := (List.range n).map fun i => [.jump 1,.tail (i+1)]
  let finite := entries (links ++ [[.ret false]])
  let cycle := entries (links ++ [[.tail 0]])
  let jumps : List (Instr Unit Unit) := (List.range n).map (fun i => .jump (i+1)) ++ [.ret true]
  unless finite.size == n+1 && finite.all (· == some false) &&
      cycle.size == n+1 && cycle.all Option.isNone && entries [jumps] == #[some true] do
    throw (IO.userError "incorrect finite or cyclic silent fork outcome")
  IO.println s!"{finite.size} finite entries, {cycle.size} cyclic entries and a {n}-jump procedure"
