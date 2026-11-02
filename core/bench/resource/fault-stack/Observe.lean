import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core Vive.Core.Reference

/-- Model values also exercise borrowed aliases, sparse cells and both live regions of a cursor. -/
private def nested : IO Unit := do
  let owner : Value := .owner 3 #[1]
  let cursor : Compaction Value := ⟨#[owner], 2, [Value.opaque "File" 7, Value.owner 5 #[7,8]]⟩
  let value := Value.record [
    .owner 2 #[255,256], .buffer 4 #[.reference owner, .opaque "File" 4],
    .compact 5 cursor, .indexed 2 #[some (.owner 4 #[1]), none, some (.opaque "Socket" 9)],
    .slice #[owner] 0 1, .byteView ⟨0,0,1⟩]
  let initial : Memory := { owners := 10, held := 23, attempts := 17, released := #[0],
                            hostReleased := #[("Prior",0)], regions := #[⟨#[33]⟩] }
  let final := release value initial
  unless final.held == 5 && final.released == #[0,4,5,3,2] &&
      final.hostReleased == #[("Prior",0),("Socket",9),("File",7),("File",4)] &&
      final.attempts == 17 && final.owners == 10 && final.regions.map ByteArray.data == #[#[33]] do
    throw <| IO.userError "nested release lost or repeated an owning leaf"
  let repeated := release (.record [owner,owner]) {}
  unless repeated.released == #[3,3] do throw <| IO.userError "raw duplicate ownership was not observable"

def main (args : List String) : IO Unit := do
  let [source] := args | throw <| IO.userError "expected the fault-stack source"
  nested
  let checked ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry checked "fault_stack")
  for depth in [0,2,7,31] do
    let allocations := 2 * (depth + 1)
    for crash in [0,1] do
      for length in [0,1] do
        for deny in [:allocations+1] do
          let trace : ByteArray := if length = 0 then ⟨#[]⟩ else ⟨#[49]⟩
          let policy : RunPolicy := { denyAttempt := if deny = allocations then none else some deny }
          let (r, regions) ← IO.ofExcept (entry.runObserved
            [.word depth.toUInt64, .word crash.toUInt64, .mutbytes trace] (policy := policy))
          let fault := crash = 1 && length = 1 && deny = allocations
          let expected := (List.range deny).reverse
          let mark := (regions[0]!.data[0]?).getD 49
          unless !r.ok && r.fault.isSome == fault && r.ownersReleased.toList == expected &&
              r.ownersCreated == deny && r.elementsHeld == 0 &&
              r.allocationsAttempted == min allocations (deny+1) &&
              mark == (if length = 0 then 49 else if fault then 171 else 85) do
            throw <| IO.userError s!"depth {depth}, denial {deny}: {repr r}, marker {mark}"
          IO.println s!"{depth} {crash} {length} {deny} {r.allocationsAttempted} {mark} {String.intercalate "," (r.ownersReleased.toList.map toString)}"
