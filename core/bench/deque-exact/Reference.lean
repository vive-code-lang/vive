import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def natural (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,examples] := args | throw (IO.userError "expected source and input tape")
  let p ← Vive.Compiler.load source
  let mut rows := 0
  for line in (← IO.FS.readFile examples).trim.splitOn "\n" do
    let n :: cap :: pivot :: extra :: mode :: result :: image ← (line.splitOn " ").mapM natural
      | throw (IO.userError "invalid exact reserve case")
    let dest : ByteArray := ⟨Array.replicate image.length 255⟩
    let inputs := .mutbytes dest :: [n,cap,pivot,extra,mode].map (fun i => HostInput.word i.toUInt64)
    let (report,memory) ← IO.ofExcept (runHostObserved p "exact_trace" inputs 2000000)
    unless report.ok && report.fault.isNone && report.word == some result.toUInt64 &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        memory.map ByteArray.data == #[(image.map Nat.toUInt8).toArray] do
      throw (IO.userError s!"exact reserve {n}/{cap}+{extra}, mode {mode}: {repr report}")
    rows := rows+1
  IO.println s!"{rows} exact Reference sequences, split shapes and balanced owners"
