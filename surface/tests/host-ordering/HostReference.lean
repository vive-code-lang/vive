import Vive.Compiler.Load
import Vive.Core.Run
import Vive.JsonInput
import Lean

/-! Input-only transport into the actual checked Core host-value machine.
    The receiver owns all expected outcomes; this observer does not read them. -/
open Vive.Core Lean

partial def decodeHostInput (input : Json) : Except String HostInput := do
  match ← input.getObjValAs? String "kind" with
  | "word" =>
    let value ← input.getObjValAs? Nat "value"
    unless value < 2^64 do throw "host word exceeds unsigned 64-bit range"
    return .word value.toUInt64
  | "boolean" => return .boolean (← input.getObjValAs? Bool "value")
  | "text" => return .text (← input.getObjValAs? String "value")
  | "record" =>
    let name ← input.getObjValAs? String "name"
    let fields ← input.getObjValAs? (Array Json) "fields"
    return .record name (← fields.toList.mapM decodeHostInput)
  | "slice" =>
    let items ← input.getObjValAs? (Array Json) "items"
    return .slice (← items.toList.mapM decodeHostInput)
  | _ => throw "unsupported host input tag"

def main (args : List String) : IO UInt32 := do
  let [source,tape] := args | IO.eprintln "expected Core source and JSON input-row array"; return 2
  let program ← Vive.Compiler.load source
  let rows ← IO.ofExcept (← Vive.JsonInput.readFile tape).getArr?
  let mut cache : Std.HashMap String HostEntry := {}
  let mut observations : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let procedure ← IO.ofExcept (row.getObjValAs? String "procedure")
    let values ← IO.ofExcept (row.getObjValAs? (Array Json) "inputs")
    let inputs ← IO.ofExcept (values.toList.mapM decodeHostInput)
    let prepared ← match cache[procedure]? with
      | some prepared => pure prepared
      | none => do
        let prepared ← IO.ofExcept (prepareHostEntry program procedure)
        cache := cache.insert procedure prepared
        pure prepared
    let (result,regions) ← IO.ofExcept (prepared.runObserved inputs)
    observations := observations.push (Json.mkObj [
      ("id",toJson id), ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map (fun (_,value) => value.toNat))),
      ("fault",toJson result.fault), ("allocations",toJson result.allocationsAttempted),
      ("owners_created",toJson result.ownersCreated), ("owners_released",toJson result.ownersReleased),
      ("elements_held",toJson result.elementsHeld),
      ("byte_regions",toJson (regions.map (fun region => region.data.map UInt8.toNat)))])
  IO.println (Json.compress (Json.arr observations))
  return 0
