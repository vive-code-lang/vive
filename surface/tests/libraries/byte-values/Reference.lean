import Vive.Compiler.CommandSource
import Vive.Core.Run
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let (source, entry?, cases) ← match args with
    | [source, entry, cases] => pure (source, some entry, cases)
    | [source, cases] => pure (source, none, cases)
    | _ => IO.eprintln "expected source, optional entry and JSON inputs"; return 2
  let input ← Vive.Compiler.CommandSource.capture source
  let program ← Vive.Compiler.checkFiles input.files
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let mut cache : Std.HashMap String HostEntry := {}
  let mut observations : Array Json := #[]
  for row in rows do
    let name ← entry?.elim (IO.ofExcept (row.getObjValAs? String "procedure")) pure
    let prepared ← match cache[name]? with
      | some entry => pure entry
      | none => do
        let symbol ← IO.ofExcept (input.resolve program name)
        let entry ← IO.ofExcept (prepareHostEntry program symbol)
        cache := cache.insert name entry
        pure entry
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let octets ← IO.ofExcept (row.getObjValAs? (Array Nat) "bytes")
    let words ← IO.ofExcept (row.getObjValAs? (List Nat) "inputs")
    let writable ← IO.ofExcept (row.getObjValAs? Bool "mutable")
    unless octets.all (· < 256) && words.all (· < 2^64) do
      throw (IO.userError "invalid byte or word input")
    let data : ByteArray := ⟨octets.map Nat.toUInt8⟩
    let incoming := if writable then HostInput.mutbytes data else HostInput.bytes data
    let (result, memory) ← IO.ofExcept (prepared.runObserved (incoming :: words.map (HostInput.word ∘ Nat.toUInt64)))
    observations := observations.push (Json.mkObj [
      ("id",toJson id), ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map (fun (_, value) => value.toNat))),
      ("fault",toJson result.fault), ("bytes",toJson (memory[0]!.data.map UInt8.toNat)),
      ("memory_count",toJson memory.size), ("allocations",toJson result.allocationsAttempted),
      ("owners_created",toJson result.ownersCreated), ("owners_released",toJson result.ownersReleased),
      ("elements_held",toJson result.elementsHeld)])
  IO.println (Json.compress (Json.arr observations))
  return 0
