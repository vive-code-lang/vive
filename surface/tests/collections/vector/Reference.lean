import Vive.Core.Run
import Vive.Compiler.Load
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let path :: cases := args | IO.eprintln "expected source then inputs/denied-attempt cases"; return 2
  let (entry, cases) := match cases with
    | "--entry" :: name :: rest => (name, rest)
    | _ => ("surface_export", cases)
  let program ← Vive.Compiler.load path
  for item in cases do
    let [words, denied] := item.splitOn "/" | throw (IO.userError "expected inputs/denial")
    let inputs ← (words.splitOn ",").mapM fun word => do
      let some n := word.toNat? | throw (IO.userError "expected unsigned input")
      if n ≥ 2 ^ 64 then throw (IO.userError "input exceeds word")
      pure n.toUInt64
    let deny ← if denied == "-1" then pure none else do
      let some n := denied.toNat? | throw (IO.userError "expected denial index or -1")
      pure (some n)
    let (result, _) ← IO.ofExcept (runHostObserved program entry
      (inputs.map HostInput.word) 1000000 { denyAttempt := deny })
    IO.println (Json.compress (Json.mkObj [
      ("status", toJson (if result.ok then "returned" else "trap")),
      ("words", toJson (result.outputs.map fun (_, value) => value.toNat)),
      ("allocation_attempts", toJson result.allocationsAttempted),
      ("elements_held", toJson result.elementsHeld), ("fault", toJson result.fault)]))
  return 0
