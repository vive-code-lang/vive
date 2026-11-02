import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let (source, tape, injected) ← match args with
    | [s, t] => pure (s, t, false)
    | [s, t, "deny"] => pure (s, t, true)
    | _ => throw (IO.userError "expected source, cases and optional deny mode")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let entry::fields := line.splitOn " " | throw (IO.userError "empty row")
    let nums ← fields.mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let gold::revInputs := nums.reverse | throw (IO.userError "missing expected result")
    let (inputs, policy) ← if injected then do
      let denial::remaining := revInputs | throw (IO.userError "missing allocation attempt")
      pure (remaining.reverse, ({ denyAttempt := if denial == 1000000 then none else some denial } : RunPolicy))
    else pure (revInputs.reverse, ({} : RunPolicy))
    let values := inputs.map (fun v => HostInput.word v.toUInt64)
    let (r,_) ← IO.ofExcept (runHostObserved p entry values 3500000 policy)
    unless r.ok && r.fault.isNone && r.word == some gold.toUInt64 && r.elementsHeld == 0 &&
        r.ownersCreated == r.ownersReleased.size do throw (IO.userError s!"{entry} {nums}: {repr r}")
    count := count+1
  IO.println s!"{count} bound histories"
