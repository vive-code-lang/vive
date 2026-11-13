import Vive.Compiler.Load
import Vive.Core.Run
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let [source, entry, cases] := args | IO.eprintln "expected source, entry, JSON cases"; return 2
  let program ← Vive.Compiler.load source
  let prepared ← IO.ofExcept (prepareHostEntry program entry)
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let mut accepted := 0
  for (row, index) in rows.toList.zipIdx do
    let octets ← IO.ofExcept (row.getObjValAs? (Array Nat) "bytes")
    unless octets.all (· < 256) do throw (IO.userError "invalid input byte")
    let data : ByteArray := ⟨octets.map Nat.toUInt8⟩
    let words ← IO.ofExcept (row.getObjValAs? (List Nat) "inputs")
    unless words.all (· < 2^64) do throw (IO.userError "invalid input word")
    let inputs := HostInput.bytes data :: words.map (HostInput.word ∘ Nat.toUInt64)
    let (result, memory) ← IO.ofExcept (prepared.runObserved inputs)
    let wanted ← IO.ofExcept (row.getObjValAs? Bool "ok")
    let outputs ← IO.ofExcept (row.getObjValAs? (List Nat) "words")
    unless result.ok == wanted && result.fault.isNone &&
        result.outputs.map (fun (_, value) => value.toNat) == outputs &&
        memory.size == 1 && memory[0]!.data == data.data &&
        result.allocationsAttempted == 0 && result.ownersCreated == 0 &&
        result.ownersReleased.isEmpty && result.elementsHeld == 0 do
      throw (IO.userError s!"case {index}: {repr result}; expected {wanted}/{outputs}")
    if result.ok then accepted := accepted + 1
  IO.println (Json.compress (Json.mkObj [
    ("cases",toJson rows.size), ("accepted",toJson accepted),
    ("refused",toJson (rows.size-accepted)), ("unchanged_memory",toJson rows.size),
    ("allocations",toJson (0 : Nat))]))
  return 0
