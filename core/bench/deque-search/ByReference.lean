import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,examples] := args | throw (IO.userError "expected checked source and Rust traces")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile examples).trim.splitOn "\n" do
    let n :: pivot :: key :: mode :: result :: image ← (line.splitOn " ").mapM number
      | throw (IO.userError "invalid deque example")
    let destination : ByteArray := ⟨Array.replicate image.length 255⟩
    let args := .mutbytes destination :: [n,pivot,key,mode].map (fun v => HostInput.word v.toUInt64)
    let (report, memory) ← IO.ofExcept (runHostObserved p "by_trace" args 1000000)
    unless report.ok && report.word == some result.toUInt64 && report.fault.isNone &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        memory.map ByteArray.data == #[(image.map Nat.toUInt8).toArray] do
      throw (IO.userError s!"deque {n} {pivot} {key} {mode}: {repr report}")
    if mode == 2 then
      let (direct, _) ← IO.ofExcept (runHostObserved p "simple_queries"
        ([n, pivot, key].map (fun v => HostInput.word v.toUInt64)) 4000000 {})
      unless direct.ok && direct.word == some result.toUInt64 && direct.fault.isNone do
        throw (IO.userError s!"projected query {n} {pivot} {key}: {repr direct}")
    count := count+1
  IO.println s!"{count} reference outcomes with exact Rust resident and comparison order"
