import Vive.Compiler.Load
import Vive.Core.Run
import Vive.JsonInput
import Lean

/-! Input-only transport into the checked reference machine. The tape contains
    no expected answers; literal comparisons belong to the Python receiver. -/
open Vive.Core Lean

partial def decodeInput (names : Vive.Source.FileNames) (input : Json) : Except String HostInput := do
  match ← input.getObjValAs? String "kind" with
  | "word" =>
    let value ← input.getObjValAs? Nat "value"
    unless value < 2^64 do throw "input word exceeds unsigned 64-bit range"
    return .word value.toUInt64
  | "text" => return .text (← input.getObjValAs? String "value")
  | "record" =>
    let name ← input.getObjValAs? String "name"
    let fields ← input.getObjValAs? (Array Json) "fields"
    return .record (names.nominals.getD name name) (← fields.toList.mapM (decodeInput names))
  | "slice" =>
    let items ← input.getObjValAs? (Array Json) "items"
    return .slice (← items.toList.mapM (decodeInput names))
  | _ => throw "unsupported host-input kind"

def main (args : List String) : IO UInt32 := do
  let [source,tape] := args | IO.eprintln "expected Core source and input tape"; return 2
  let path ← IO.FS.realPath source
  let files ← Vive.Source.load path
  let names := files.names.getD path.toString {}
  let program ← Vive.Compiler.checkFiles files
  let rows ← IO.ofExcept (← Vive.JsonInput.readFile tape).getArr?
  let mut observations : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let procedure ← IO.ofExcept (row.getObjValAs? String "procedure")
    let values ← IO.ofExcept (row.getObjValAs? (Array Json) "inputs")
    let inputs ← IO.ofExcept (values.toList.mapM (decodeInput names))
    let (result,regions) ← IO.ofExcept (runHostObserved program (names.symbol procedure) inputs)
    observations := observations.push (Json.mkObj [
      ("id",toJson id), ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map (fun (_,value) => value.toNat))),
      ("fault",toJson result.fault), ("allocations",toJson result.allocationsAttempted),
      ("owners_created",toJson result.ownersCreated), ("owners_released",toJson result.ownersReleased),
      ("elements_held",toJson result.elementsHeld),
      ("byte_regions",toJson (regions.map (fun region => region.data.map UInt8.toNat)))])
  IO.println (Json.compress (Json.arr observations))
  return 0
