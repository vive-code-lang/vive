import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected source and cases")
  let prog ← Vive.Compiler.load source
  let mut cases := 0
  for row in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let xs ← (row.splitOn " ").mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let [n,order,width,code,denied,ok,expected] := xs | throw (IO.userError "invalid case")
    let inputs := [n,order,width,code].map (fun x => HostInput.word x.toUInt64)
    let policy : RunPolicy := { denyAttempt := if denied == 1000000 then none else some denied }
    let (r,_) ← IO.ofExcept (runHostObserved prog "owned_key_image" inputs 3000000 policy)
    unless r.fault.isNone && r.ok == (ok == 1) && r.word == (if ok == 1 then some expected.toUInt64 else none) &&
        r.elementsHeld == 0 && r.ownersCreated == r.ownersReleased.size do throw (IO.userError s!"{xs}: {repr r}")
    cases := cases+1
  IO.println s!"{cases} owned-key histories"
