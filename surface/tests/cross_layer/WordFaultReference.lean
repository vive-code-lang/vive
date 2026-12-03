import Vive.Core.Run
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let [manifest] := args | IO.eprintln "expected one manifest"; return 2
  let requests ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))
  let requests ← IO.ofExcept requests.getArr?
  for request in requests do
    let subject ← IO.ofExcept (request.getObjValAs? String "subject")
    let path ← IO.ofExcept (request.getObjValAs? String "path")
    let entry ← IO.ofExcept (request.getObjValAs? String "entry")
    let cases ← IO.ofExcept (request.getObjValAs? (Array (Array Nat)) "cases")
    let program ← Vive.Compiler.load path
    -- Core specializes procedure names before preparing the public Reference
    -- entry. Preserve its exact symbol and original lexical source anchor.
    let lowered ← IO.ofExcept (lowerKeys program entry)
    let mut sites : Array Json := #[]
    for proc in lowered.procs do
      let origins := program.procs.filter fun source =>
        source.decl.origin == proc.decl.origin && source.decl.location == proc.decl.location
      for (instruction, pc) in proc.code.toList.zipIdx do
        if let .fault := instruction then
          let [source] := origins | throw (IO.userError "ambiguous fault source anchor")
          let some line := proc.decl.body[pc]? | throw (IO.userError "missing fault source line")
          sites := sites.push (Json.mkObj [
            ("source_procedure", toJson source.decl.sourceName),
            ("procedure", toJson proc.decl.name), ("location", toJson line.location)])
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
      ("fault_sites", Json.arr sites), ("observed", Json.arr observations)]))
  return 0
