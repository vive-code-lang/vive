import Vive.Compiler.Load
import Vive.Core.Run
import Lean

/-! Observe actual Core host execution over independently supplied word spans.
    Input rows contain no required oracle fields. Public-host refusal publishes
    no words, even when an internal provider retains an ordinary-error payload.
    Fault strings are emitted unchanged for the separate receiver to check. -/

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let [source, cases] := args
    | IO.eprintln "expected source and JSON row array"; return 2
  let program ← Vive.Compiler.load source
  let rows ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile cases))).getArr?)
  let mut observations : Array Json := #[]
  for row in rows do
    let id ← IO.ofExcept (row.getObjValAs? String "id")
    let procedure ← IO.ofExcept (row.getObjValAs? String "procedure")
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
    let data := backing.map Nat.toUInt64
    let view := data.toSubarray first last
    let inputs := HostInput.span view :: words.map (HostInput.word ∘ Nat.toUInt64)
    let (result, regions) ← IO.ofExcept (runHostObserved program procedure inputs)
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
  IO.println (Json.compress (Json.arr observations))
  return 0
