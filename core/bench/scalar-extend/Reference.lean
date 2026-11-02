import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def natural (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let n :: cap :: first :: stop :: result :: raw ← (line.splitOn " ").mapM natural
      | throw (IO.userError "invalid scalar case")
    let (original,out) := (raw.take (n*8), raw.drop (n*8))
    let input : ByteArray := ⟨(original.map Nat.toUInt8).toArray⟩
    let dest : ByteArray := ⟨Array.replicate (cap*8) 255⟩
    let args := .bytes input :: .mutbytes dest :: [n,cap,first,stop].map (fun v => HostInput.word v.toUInt64)
    let (report,memory) ← IO.ofExcept (runHostObserved p "extend_case" args 100000)
    unless report.ok && report.word == some result.toUInt64 && report.fault.isNone &&
        report.elementsHeld == 0 && report.ownersCreated == 0 &&
        memory.map ByteArray.data == #[input.data,(out.map Nat.toUInt8).toArray] do
      throw (IO.userError s!"scalar range {n}/{cap} {first}..{stop} {repr report}")
    count := count+1
  IO.println s!"{count} exact scalar extensions and refusals"
