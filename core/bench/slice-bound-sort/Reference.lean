import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let (source, tape, denied) ← match args with
    | [s, t] => pure (s, t, false)
    | [s, t, "deny"] => pure (s, t, true)
    | _ => throw (IO.userError "expected source, cases and optional deny mode")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let entry::fields := line.splitOn " " | throw (IO.userError "missing entry")
    let nums ← fields.mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let digest::opened::revInputs := nums.reverse | throw (IO.userError "missing result")
    let (inputs, policy) ← if denied then do
      let attempt::remaining := revInputs | throw (IO.userError "missing denied attempt")
      pure (remaining.reverse, ({ denyAttempt := some attempt } : RunPolicy))
    else pure (revInputs.reverse, ({} : RunPolicy))
    let (r,_) ← IO.ofExcept (runHostObserved p entry (inputs.map (fun v => HostInput.word v.toUInt64)) 3500000 policy)
    if let some attempt := policy.denyAttempt then
      unless r.allocationsAttempted == attempt + 1 do throw (IO.userError s!"{entry} {nums}: wrong final allocation {r.allocationsAttempted}")
    unless r.fault.isNone && r.ok == (opened == 1) && (opened == 0 || r.word == some digest.toUInt64) &&
        r.elementsHeld == 0 && r.ownersCreated == r.ownersReleased.size do throw (IO.userError s!"{entry} {nums}: {repr r}")
    count:=count+1
  IO.println s!"{count} scoped sorts"
