import Vive.Values.Run
import Vive.Values.Syntax
import Lean

open Vive.Values Lean

def main (args : List String) : IO UInt32 := do
  let path :: words := args | IO.eprintln "expected source path and input words"; return 2
  let program ← IO.ofExcept (check (← readProgram path))
  for word in words do
    let some n := word.toNat? | IO.eprintln "expected unsigned decimal input"; return 2
    if n ≥ 2 ^ 64 then IO.eprintln "input exceeds word transport"; return 2
    let (result, _) ← IO.ofExcept (runHostObserved program "outcome" [.word n.toUInt64])
    let outputs := result.outputs.map fun (name, value) => (name, toJson value.toNat)
    IO.println (Json.compress (Json.mkObj [
      ("input", toJson n), ("ok", toJson result.ok),
      ("outputs", Json.mkObj outputs), ("fault", toJson result.fault)]))
  return 0
