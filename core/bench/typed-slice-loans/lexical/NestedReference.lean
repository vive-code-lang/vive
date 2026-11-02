import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let (source,rows,name) ← match args with
    | [s,r] => pure (s,r,"nested_witness")
    | [s,r,n] => pure (s,r,n)
    | _ => throw (IO.userError "expected source, cases and optional entry")
  let p ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry p name)
  let mut count := 0
  for line in (← IO.FS.readFile rows).trim.splitOn "\n" do
    let nums ← (line.splitOn " ").mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let expected::reversed := nums.reverse | throw (IO.userError "missing nested result")
    let (r,_) ← IO.ofExcept (entry.runObserved (reversed.reverse.map fun x => HostInput.word x.toUInt64) 100000)
    unless r.ok && r.fault.isNone && r.word == some expected.toUInt64 && r.elementsHeld == 0 &&
        r.ownersCreated == r.ownersReleased.size do throw (IO.userError s!"{nums}: {repr r}")
    count := count+1
  IO.println s!"{count} checked nested histories"
