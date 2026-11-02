import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def natural (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,examples] := args | throw (IO.userError "expected checked source and resize observations")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile examples).trim.splitOn "\n" do
    let n :: cap :: pivot :: target :: stop :: method :: result :: image ← (line.splitOn " ").mapM natural
      | throw (IO.userError "invalid resize example")
    let dest : ByteArray := ⟨Array.replicate image.length 255⟩
    let inputs := .mutbytes dest :: [n,cap,pivot,target,stop,method].map (fun v => HostInput.word v.toUInt64)
    let (report,memory) ← IO.ofExcept (runHostObserved p "resize_trace" inputs 1000000)
    unless report.ok && report.fault.isNone && report.word == some result.toUInt64 &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        memory.map ByteArray.data == #[(image.map Nat.toUInt8).toArray] do
      throw (IO.userError s!"resize {n} {cap} {pivot} {target} {stop} {method} {repr report}")
    count := count+1
  IO.println s!"{count} exact Reference sequences and balanced owner histories"
