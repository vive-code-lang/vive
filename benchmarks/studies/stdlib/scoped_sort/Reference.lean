import Vive.Values.Run
open Vive.Values

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected source and cases")
  let p ← IO.ofExcept (check (← readProgram source))
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let entry::fields := line.splitOn " " | throw (IO.userError "missing entry")
    let nums ← fields.mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let digest::opened::inputs := nums.reverse | throw (IO.userError "missing result")
    let (r,_) ← IO.ofExcept (runHostObserved p entry (inputs.reverse.map (fun v => HostInput.word v.toUInt64)) 3500000 {})
    unless r.fault.isNone && r.ok == (opened == 1) && (opened == 0 || r.word == some digest.toUInt64) &&
        r.elementsHeld == 0 && r.ownersCreated == r.ownersReleased.size do throw (IO.userError s!"{entry} {nums}: {repr r}")
    count:=count+1
  IO.println s!"{count} scoped sorts"
