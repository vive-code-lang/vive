import Vive.Values.Run
import Vive.Values.Syntax
import Lean

open Vive.Values Lean

def main (args : List String) : IO UInt32 := do
  let [manifest] := args | IO.eprintln "expected one manifest"; return 2
  let requests ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))
  let requests ← IO.ofExcept requests.getArr?
  for request in requests do
    let subject ← IO.ofExcept (request.getObjValAs? String "subject")
    let path ← IO.ofExcept (request.getObjValAs? String "path")
    let entry ← IO.ofExcept (request.getObjValAs? String "entry")
    let cases ← IO.ofExcept (request.getObjValAs? (Array (Array Nat)) "cases")
    let program ← IO.ofExcept (check (← readProgram path))
    -- Only the immutable checked entry is shared; each run creates fresh state.
    let prepared ← IO.ofExcept (prepareHostEntry program entry)
    let mut observations : Array Json := #[]
    for fields in cases do
      let inputs ← fields.toList.mapM fun n => do
        if n ≥ 2 ^ 64 then throw (IO.userError "input exceeds word transport")
        pure n.toUInt64
      let (result, _) ← IO.ofExcept (prepared.runObserved (inputs.map HostInput.word))
      observations := observations.push (Json.mkObj [
        ("inputs", toJson (inputs.map UInt64.toNat)), ("ok", toJson result.ok),
        ("words", toJson (result.outputs.map fun (_, value) => value.toNat)),
        ("fault", toJson result.fault)])
    IO.println (Json.compress (Json.mkObj [("subject", toJson subject),
      ("observed", Json.arr observations)]))
  return 0
