import Vive.Compiler.Load
import Vive.Core.Run
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let [source, entry, cases] := args
    | IO.eprintln "expected source, entry, input tape"; return 2
  let program ← Vive.Compiler.load source
  let prepared ← IO.ofExcept (prepareHostEntry program entry)
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let mut observed : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let kind ← IO.ofExcept (row.getObjValAs? String "kind")
    let data ← IO.ofExcept (row.getObjValAs? (Array Nat) "data")
    let words ← IO.ofExcept (row.getObjValAs? (List Nat) "inputs")
    unless data.all (· < 2^64) && words.all (· < 2^64) do
      throw (IO.userError "input exceeds word transport")
    let incoming ← match kind with
      | "bytes" =>
        unless data.all (· < 256) do throw (IO.userError "input exceeds byte transport")
        pure [HostInput.bytes ⟨data.map Nat.toUInt8⟩]
      | "span" => pure [HostInput.span ((data.map Nat.toUInt64).toSubarray)]
      | "none" => pure []
      | _ => throw (IO.userError "unknown input carrier")
    let (result, memory) ← IO.ofExcept (prepared.runObserved
      (incoming ++ words.map (HostInput.word ∘ Nat.toUInt64)))
    observed := observed.push (Json.mkObj [
      ("id",toJson id), ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map (fun (_, value) => value.toNat))),
      ("fault",toJson result.fault),
      ("byte_regions",toJson (memory.map (fun region => region.data.map UInt8.toNat))),
      ("allocations",toJson result.allocationsAttempted),
      ("owners_created",toJson result.ownersCreated),
      ("owners_released",toJson result.ownersReleased),
      ("elements_held",toJson result.elementsHeld)])
  IO.println (Json.compress (Json.arr observed))
  return 0
