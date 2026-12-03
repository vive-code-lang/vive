import Vive.Compiler.Load
import Vive.Core.Run
import Vive.Core.KeyLower
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let [source, entry, cases] := args
    | IO.eprintln "expected source, entry, JSON cases"; return 2
  let program ← Vive.Compiler.load source
  -- Resolve native/reference specialization names through the original source
  -- anchor; the Python receiver checks every site against the frozen provider.
  let lowered ← IO.ofExcept (lowerKeys program entry)
  let mut sites : Array Json := #[]
  for proc in lowered.procs do
    let origins := program.procs.filter fun original =>
      original.decl.origin == proc.decl.origin && original.decl.location == proc.decl.location
    for (instruction, pc) in proc.code.toList.zipIdx do
      if let .fault := instruction then
        let [original] := origins | throw (IO.userError "ambiguous fault source anchor")
        let some line := proc.decl.body[pc]? | throw (IO.userError "missing fault source line")
        sites := sites.push (Json.mkObj [
          ("source_procedure",toJson original.decl.sourceName),
          ("procedure",toJson proc.decl.name), ("location",toJson line.location)])
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let prepared ← IO.ofExcept (prepareHostEntry program entry)
  let mut observations : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let octets ← IO.ofExcept (row.getObjValAs? (Array Nat) "bytes")
    unless octets.all (· < 256) do throw (IO.userError "invalid input byte")
    let data : ByteArray := ⟨octets.map Nat.toUInt8⟩
    let words ← IO.ofExcept (row.getObjValAs? (List Nat) "inputs")
    unless words.all (· < 2^64) do throw (IO.userError "invalid input word")
    let inputs := HostInput.bytes data :: words.map (HostInput.word ∘ Nat.toUInt64)
    let (result, memory) ← IO.ofExcept (prepared.runObserved inputs)
    let wanted ← IO.ofExcept (row.getObjValAs? Bool "ok")
    let outputs ← IO.ofExcept (row.getObjValAs? (List Nat) "words")
    unless result.ok == wanted &&
        result.outputs.map (fun (_, value) => value.toNat) == outputs &&
        memory.size == 1 && memory[0]!.data == data.data &&
        result.allocationsAttempted == 0 && result.ownersCreated == 0 &&
        result.ownersReleased.isEmpty && result.elementsHeld == 0 do
      throw (IO.userError s!"case {id}: {repr result}; expected {wanted}/{outputs}")
    observations := observations.push (Json.mkObj [
      ("id",toJson id), ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map (fun (_, value) => value.toNat))),
      ("fault",toJson result.fault), ("unchanged_memory",toJson true),
      ("allocations",toJson (0 : Nat))])
  IO.println (Json.compress (Json.mkObj [
    ("cases",toJson rows.size), ("fault_sites",Json.arr sites),
    ("observations",Json.arr observations)]))
  return 0
