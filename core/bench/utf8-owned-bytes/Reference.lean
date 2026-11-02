import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected string history source and reference tape")
  let program ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let prepare :: mode :: cut :: denied :: ok :: attempts :: n :: tail ← (line.splitOn " ").mapM number
      | throw (IO.userError "incomplete owned text history")
    let raw := ByteArray.mk ((tail.take n).map Nat.toUInt8).toArray
    let emitted := (tail.drop n).map Nat.toUInt8
    let dst := ByteArray.mk (Array.replicate (n+64) 165)
    let wanted := ByteArray.mk (emitted.toArray ++ Array.replicate (n+64-emitted.length) 165)
    let policy : RunPolicy := {denyAttempt := if denied == 18446744073709551615 then none else some denied}
    let args := [HostInput.bytes raw, .mutbytes dst, .word prepare.toUInt64, .word mode.toUInt64, .word cut.toUInt64]
    let (result, frames) ← IO.ofExcept (runHostObserved program "string_history" args 3000000 policy)
    let expected := if ok == 0 then none else some ((emitted.headD 0).toUInt64)
    unless result.fault.isNone && result.ok == (ok == 1) && result.word == expected &&
        result.allocationsAttempted == attempts && result.elementsHeld == 0 &&
        result.ownersCreated == result.ownersReleased.size && frames.map ByteArray.data == #[raw.data,wanted.data] do
      throw (IO.userError s!"owned text mismatch {prepare} {mode} {cut} {denied} {raw.size}: {repr result}")
    count := count+1
  IO.println s!"{count} complete owned text frames"
