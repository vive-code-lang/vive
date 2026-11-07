import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected replacement source and tape")
  let program ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry program "replace_history")
  let mut count := 0
  for rawLine in (← IO.FS.lines tape) do
    let line := rawLine.trim
    let extra :: lo :: hi :: first :: stop :: insert :: deny :: ok :: attempts :: n :: m :: xs ←
        (line.splitOn " ").mapM number | throw (IO.userError "incomplete replacement frame")
    let bytes := fun (ns : List Nat) => ByteArray.mk ((ns.map Nat.toUInt8).toArray)
    let left := bytes (xs.take n)
    let right := bytes ((xs.drop n).take m)
    let encoded := bytes (xs.drop (n+m))
    let output := ByteArray.mk (Array.replicate (40+n+3*m+1) 165)
    let wanted := encoded.data ++ Array.replicate (output.size-encoded.size) 165
    let policy : RunPolicy := {denyAttempt := if deny == 18446744073709551615 then none else some deny}
    let inputs := [HostInput.bytes left, .bytes right, .mutbytes output] ++
      [extra,lo,hi,first,stop,insert].map (fun x => .word x.toUInt64)
    let (report, frames) ← IO.ofExcept (entry.runObserved inputs 4000000 policy)
    let value := if ok == 0 then none else some (encoded.data[0]!.toUInt64)
    unless report.fault.isNone && report.ok == (ok == 1) && report.word == value &&
        report.allocationsAttempted == attempts && report.elementsHeld == 0 &&
        report.ownersCreated == report.ownersReleased.size && frames.map ByteArray.data == #[left.data,right.data,wanted] do
      throw (IO.userError s!"replacement case {count}: {repr report}")
    count := count+1
  IO.println s!"{count} complete two-string frames"
