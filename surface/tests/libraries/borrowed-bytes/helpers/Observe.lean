import Vive.Compiler.Load
import Vive.Core.Run
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let [source, entry, cases] := args
    | IO.eprintln "expected source, entry, JSON inputs"; return 2
  let program ← Vive.Compiler.load source
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let prepared ← IO.ofExcept (prepareHostEntry program entry)
  let mut observations : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let octets ← IO.ofExcept (row.getObjValAs? (Array Nat) "bytes")
    let words ← IO.ofExcept (row.getObjValAs? (List Nat) "inputs")
    unless octets.all (· < 256) && words.all (· < 2^64) do
      throw (IO.userError "invalid byte or word input")
    let data : ByteArray := ⟨octets.map Nat.toUInt8⟩
    let inputs := HostInput.bytes data :: words.map (HostInput.word ∘ Nat.toUInt64)
    let (result, memory) ← IO.ofExcept (prepared.runObserved inputs)
    observations := observations.push (Json.mkObj [
      ("id",toJson id), ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map (fun (_, value) => value.toNat))),
      ("fault",toJson result.fault),
      ("unchanged_memory",toJson (memory.size == 1 && memory[0]!.data == data.data)),
      ("allocations",toJson result.allocationsAttempted)])
  IO.println (Json.compress (Json.arr observations))
  return 0
