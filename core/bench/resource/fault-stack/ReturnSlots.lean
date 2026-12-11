import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core Vive.Core.Reference

/-- Follow the checked instruction stream until the original caller resumes. -/
private def resumeCaller (p : Checked) (policy : RunPolicy) :
    Nat → Machine.Frame → List Machine.Continuation → Memory → Result (Machine.Frame × Memory)
  | 0, _, _, _ => throw "return probe exhausted its instruction budget"
  | n+1, f, stack, mem => do
    match ← Machine.advance p policy f stack mem with
    | .next parent [] m => return (parent,m)
    | .next next more m => resumeCaller p policy n next more m
    | .stop .. => throw "caller did not resume"

private def owners (slot : Option Value) :=
  (slot.elim ({} : Memory) (fun v => release v {})).released.toList

def main (args : List String) : IO Unit := do
  let [source] := args | throw <| IO.userError "expected the return corpus"
  let p ← Vive.Compiler.load source
  let original := Value.record [.owner 7 #[11], .owner 9 #[22,33]]
  for (procedure, mode, deny, expectedOk, expectedOwners, expectedReleased) in [
      ("replace_with_windows", 0, none,   false, [9,7],   []),
      ("replace_with_windows", 1, some 0, false, [9,7],   []),
      ("replace_with_windows", 1, some 1, false, [9,7],   [20]),
      ("replace_with_windows", 1, none,   true,  [21,20], [9,7]),
      ("consume_packet",       0, none,   false, [],      [9,7])] do
    let decl ← IO.ofExcept (Machine.findProc p procedure)
    let basic : Slots := #[some (.opaque "File" 41), some original, some (.byteView ⟨1,4,3⟩)]
    let slots := if procedure == "replace_with_windows" then basic.push (some (.word mode)) else basic
    let initial : Memory := { owners := 20, held := 3 }
    let policy : RunPolicy := { denyAttempt := deny }
    let .next entered [saved] memory ← IO.ofExcept (Machine.advance p policy (Machine.frame decl slots) [] initial) |
      throw <| IO.userError "source did not enter a callee"
    let (back, m) ← IO.ofExcept (resumeCaller p policy 64 entered [saved] memory)
    let .ret outcome := back.proc.code[back.pc]! | throw <| IO.userError "expected an ordinary return successor"
    let some (Value.byteView ⟨.stored region,start,length⟩) := (back.slots[2]?).join | throw <| IO.userError "caller lost its stored view"
    let some (Value.opaque family token) := (back.slots[0]?).join | throw <| IO.userError "caller lost its file"
    let actualOwners := owners (back.slots[1]?.join)
    let releases := m.released.toList
    unless family == "File" && token == 41 && (region, start, length) == (1,4,3) && m.hostReleased.isEmpty do
      throw <| IO.userError "unpassed file or restored parent changed"
    unless outcome == expectedOk && actualOwners == expectedOwners && releases == expectedReleased do
      throw <| IO.userError s!"{procedure}/{mode}/{repr deny}: {outcome}, owners {repr actualOwners}, releases {repr releases}"
    IO.println s!"{procedure}/{mode}/{repr deny}: {outcome}, {family}/{token}, parent {region}:{start}+{length}, returned {repr actualOwners}, released {repr releases}"
