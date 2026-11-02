import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected collection source and Reference tape")
  let program ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry program "collections")
  let mut total := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let n :: q :: cap :: size :: tail ← (line.splitOn " ").mapM number
      | throw (IO.userError "incomplete collection frame")
    let keys := ByteArray.mk ((tail.take n).map Nat.toUInt8).toArray
    let queries := ByteArray.mk (((tail.drop n).take q).map Nat.toUInt8).toArray
    let expected := ((tail.drop (n+q)).map Nat.toUInt8).toArray ++ Array.replicate (cap-size) 165
    let args := [HostInput.bytes keys, .bytes queries, .mutbytes (ByteArray.mk (Array.replicate cap 165))]
    let (report, regions) ← IO.ofExcept (entry.runObserved args 20000000 {})
    unless report.ok && report.word == some size.toUInt64 && report.fault.isNone &&
      report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
      regions.map ByteArray.data == #[keys.data, queries.data, expected] do
      throw (IO.userError s!"octet collection frame {total}: {repr report}")
    total := total+1
  IO.println s!"{total} complete octet collection frames"
