import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected octet source and Reference tape")
  let program ← Vive.Compiler.load source
  let mut total := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let mode :: lo :: hi :: cap :: denied :: ok :: result :: attempts :: n :: tail ← (line.splitOn " ").mapM number
      | throw (IO.userError "incomplete octet frame")
    let data := ByteArray.mk ((tail.take n).map Nat.toUInt8).toArray
    let policy : RunPolicy := {denyAttempt := if denied == 1 then some 0 else none}
    let name := if mode == 2 then "convert" else if mode == 1 then "project_raw" else "project"
    let input := if mode == 2 then [HostInput.word lo.toUInt64] else
      [HostInput.bytes data, .word lo.toUInt64, .word hi.toUInt64, .mutbytes (ByteArray.mk (Array.replicate cap 165))]
    let (report, frames) ← IO.ofExcept (runHostObserved program name input 3000000 policy)
    let expected := if ok == 1 then some result.toUInt64 else none
    let bytes := ByteArray.mk ((tail.drop n).map Nat.toUInt8).toArray
    unless report.ok == (ok == 1) && report.word == expected && report.fault.isNone &&
      report.elementsHeld == 0 && report.allocationsAttempted == attempts &&
      (mode == 2 || (frames.map ByteArray.data == #[data.data, bytes.data])) do
      throw (IO.userError s!"octet Reference frame {total}: {repr report}")
    total := total+1
  IO.println s!"{total} complete octet frames"
