import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [mapSrc, setSrc, tape] := args | throw (IO.userError "expected sources and replay tape")
  let programs ← [mapSrc,setSrc].mapM fun (file : String) => do Vive.Compiler.load file
  let mut total := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let mode :: fork :: denial :: success :: written :: attempts :: n :: k :: rest ← (line.splitOn " ").mapM number
      | throw (IO.userError "incomplete ordered iterator frame")
    let bytes (xs : List Nat) := ByteArray.mk (xs.map Nat.toUInt8).toArray
    let source := bytes (rest.take n)
    let plan := bytes ((rest.drop n).take k)
    let expected := bytes (rest.drop (n+k))
    let output := ByteArray.mk (Array.replicate expected.size 165)
    let policy : RunPolicy := {denyAttempt := if denial == 0 then none else some (denial-1)}
    let name := if mode == 0 then "map_trace" else "set_trace"
    let (report,frames) ← IO.ofExcept (runHostObserved programs[mode]! name
      [.bytes source,.bytes plan,.word fork.toUInt64,.mutbytes output] 10000000 policy)
    let result := if success == 1 then some written.toUInt64 else none
    unless report.fault.isNone && report.ok == (success == 1) && report.word == result &&
      report.allocationsAttempted == attempts && report.elementsHeld == 0 &&
      frames.map ByteArray.data == #[source.data,plan.data,expected.data] do
      throw (IO.userError s!"iterator frame {total}: {repr report}")
    total := total+1
  IO.println s!"{total} complete ordered iterator frames"
