import Vive.Values.Run
import Vive.Values.Syntax
import Lean

open Vive.Values Lean

def main (args : List String) : IO UInt32 := do
  let path :: entry :: cases := args | IO.eprintln "expected source, entry, then comma-separated input cases"; return 2
  let program ← IO.ofExcept (check (← readProgram path))
  for words in cases do
    let fields := if words == "-" then [] else words.splitOn ","
    let inputs ← fields.mapM fun word => do
      let some n := word.toNat? | throw (IO.userError "expected unsigned decimal input")
      if n ≥ 2 ^ 64 then throw (IO.userError "input exceeds word transport")
      pure n.toUInt64
    let (result, _) ← IO.ofExcept (runHostObserved program entry (inputs.map HostInput.word))
    IO.println (Json.compress (Json.mkObj [
      ("inputs", toJson (inputs.map UInt64.toNat)), ("ok", toJson result.ok),
      ("words", toJson (result.outputs.map fun (_, value) => value.toNat)),
      ("fault", toJson result.fault)]))
  return 0
