import Vive.Compiler.CommandSource
import Vive.Core.Run
import Vive.Core.KeyLower
import Lean

/-! Observe actual Core host execution over independently supplied word spans.
    Input rows contain no required oracle fields. Public-host refusal publishes
    no words, even when an internal provider retains an ordinary-error payload.
    Fault strings are emitted unchanged for the separate receiver to check. -/

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let (source, cases, includeSites) ← match args with
    | [source, cases] => pure (source, cases, false)
    | [source, cases, "fault-sites"] => pure (source, cases, true)
    | _ => IO.eprintln "expected source, JSON row array and optional fault-sites"; return 2
  let input ← Vive.Compiler.CommandSource.capture source
  let program ← Vive.Compiler.checkFiles input.files
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let mut cache : Std.HashMap String HostEntry := {}
  let mut observations : Array Json := #[]
  let mut sites : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let name ← IO.ofExcept (row.getObjValAs? String "procedure")
    let procedure ← IO.ofExcept (input.resolve program name)
    if includeSites && !cache.contains procedure then
      let lowered ← IO.ofExcept (lowerKeys program procedure)
      for proc in lowered.procs do
        let originals := program.procs.filter fun original =>
          original.decl.origin == proc.decl.origin && original.decl.location == proc.decl.location
        for (instruction, pc) in proc.code.toList.zipIdx do
          if let .fault := instruction then
            let [original] := originals | throw (IO.userError "ambiguous Fault source anchor")
            let some line := proc.decl.body[pc]? | throw (IO.userError "missing Fault source line")
            sites := sites.push (Json.mkObj [
              ("entry",toJson name), ("source_procedure",toJson original.decl.sourceName),
              ("procedure",toJson proc.decl.name), ("location",toJson line.location)])
    let backing ← IO.ofExcept (row.getObjValAs? (Array Nat) "backing")
    let first ← IO.ofExcept (row.getObjValAs? Nat "begin")
    let last ← IO.ofExcept (row.getObjValAs? Nat "end")
    let words ← match row.getObjVal? "inputs" with
      | .ok value => IO.ofExcept (fromJson? value : Except String (List Nat))
      | .error _ => pure []
    unless backing.all (· < 2^64) && words.all (· < 2^64) do
      throw (IO.userError s!"{id}: input word outside unsigned 64-bit range")
    -- Reject malformed host ranges instead of letting toSubarray clamp them.
    unless first ≤ last ∧ last ≤ backing.size do
      throw (IO.userError s!"{id}: invalid host subarray bounds")
    let spanPosition ← match row.getObjVal? "span_position" with
      | .ok value => IO.ofExcept (fromJson? value : Except String Nat)
      | .error _ => pure 0
    unless spanPosition ≤ words.length do
      throw (IO.userError s!"{id}: span position exceeds scalar input count")
    let data := backing.map Nat.toUInt64
    let view := data.toSubarray first last
    let scalarInputs := words.map (HostInput.word ∘ Nat.toUInt64)
    let inputs := scalarInputs.take spanPosition ++ [HostInput.span view] ++
      scalarInputs.drop spanPosition
    let prepared ← match cache[procedure]? with
      | some prepared => pure prepared
      | none => do
        let prepared ← IO.ofExcept (prepareHostEntry program procedure)
        cache := cache.insert procedure prepared
        pure prepared
    let (result, regions) ← IO.ofExcept (prepared.runObserved inputs)
    observations := observations.push (Json.mkObj [
      ("id", toJson id),
      ("ok", toJson result.ok),
      ("words", toJson (result.outputs.map (fun (_, value) => value.toNat))),
      ("fault", toJson result.fault),
      ("allocations", toJson result.allocationsAttempted),
      ("owners_created", toJson result.ownersCreated),
      ("owners_released", toJson result.ownersReleased),
      ("elements_held", toJson result.elementsHeld),
      ("byte_regions", toJson (regions.map (fun region => region.data.map UInt8.toNat)))])
  let output := if includeSites then Json.mkObj [
    ("observations",Json.arr observations), ("fault_sites",Json.arr sites)]
    else Json.arr observations
  IO.println (Json.compress output)
  return 0
