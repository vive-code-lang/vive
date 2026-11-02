import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected mutation source and case tape")
  let program ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let cap :: fill :: action :: arg :: lo :: hi :: deny :: ok :: attempts :: n :: xs ← (line.splitOn " ").mapM number
      | throw (IO.userError "incomplete mutation frame")
    let raw := ByteArray.mk ((xs.take n).map Nat.toUInt8).toArray
    let emitted := (xs.drop n).map Nat.toUInt8
    let dst := ByteArray.mk (Array.replicate 1024 165)
    let wanted := ByteArray.mk (emitted.toArray ++ Array.replicate (1024-emitted.length) 165)
    let policy : RunPolicy := {denyAttempt := if deny == 18446744073709551615 then none else some deny}
    let inputs := [HostInput.bytes raw, .mutbytes dst] ++ [cap,fill,action,arg,lo,hi].map (fun x => .word x.toUInt64)
    let (report, frames) ← IO.ofExcept (runHostObserved program "mutate" inputs 4000000 policy)
    let result := if ok == 0 then none else some ((emitted.headD 0).toUInt64)
    unless report.fault.isNone && report.ok == (ok == 1) && report.word == result &&
        report.allocationsAttempted == attempts && report.elementsHeld == 0 &&
        report.ownersCreated == report.ownersReleased.size && frames.map ByteArray.data == #[raw.data,wanted.data] do
      throw (IO.userError s!"mutation mismatch {cap} {fill} {action} {arg} {lo} {hi} {deny}: {repr report}")
    count := count+1
  IO.println s!"{count} complete mutation frames"
