import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

private def bytes (values : List Nat) : ByteArray := ⟨(values.map Nat.toUInt8).toArray⟩

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected source and Rust cases")
  let program ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry program "text_storage")
  let mut cases := 0
  let mut denials := 0
  for rawLine in (← IO.FS.lines tape) do
    let line := rawLine.trim
    let n :: extra :: action :: first :: stop :: floor :: failure :: ok :: accepted :: size :: cap :: attempts :: raw ←
        (line.splitOn " ").mapM number | throw (IO.userError "incomplete storage operation")
    unless raw.length == n*3 do throw (IO.userError "unexpected byte count")
    let src := bytes (raw.take n)
    let output := bytes (raw.drop n)
    let inputs := [.bytes src, .mutbytes ⟨Array.replicate (2*n) 165⟩] ++
        [extra,action,first,stop,floor].map (fun x => .word x.toUInt64)
    let policy : RunPolicy := {denyAttempt := if failure == 0 then none else some (failure-1)}
    let (report,frames) ← IO.ofExcept (entry.runObserved inputs 800000 policy)
    let wanted := if ok == 0 then [] else [accepted.toUInt64,size.toUInt64,cap.toUInt64]
    unless report.ok == (ok != 0) && report.outputs.map Prod.snd == wanted &&
        frames.map ByteArray.data == #[src.data,output.data] && report.allocationsAttempted == attempts &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size && report.fault.isNone do
      throw (IO.userError s!"storage replay failed at case {cases}, request {action} {first} {stop} {floor}, failure {failure}, expected {wanted} and {attempts} attempts: {repr report}")
    cases := cases+1
    if failure != 0 && failure ≤ attempts then denials := denials+1
  IO.println s!"{cases} Rust storage cases, {denials} actual allocation refusals"
