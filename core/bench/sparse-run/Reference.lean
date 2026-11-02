import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def nat (text : String) : IO Nat :=
  IO.ofExcept (text.toNat?.elim (.error s!"invalid integer {text}") Except.ok)

def main (args : List String) : IO Unit := do
  let [src,tape] := args | throw (IO.userError "expected source and reference tape")
  let p ← Vive.Compiler.load src
  let mut checked := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let cap :: mask :: first :: stop :: dest :: result :: image ← (line.splitOn " ").mapM nat
      | throw (IO.userError "invalid sparse move input")
    let out : ByteArray := ⟨Array.replicate (cap * 8) 255⟩
    let inputs := .mutbytes out :: [cap,mask,first,stop,dest].map (fun i => HostInput.word i.toUInt64)
    let (report,bytes) ← IO.ofExcept (runHostObserved p "shift_trace" inputs 100000)
    unless report.ok && report.fault.isNone && report.word == some result.toUInt64 &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        bytes.map ByteArray.data == #[(image.map Nat.toUInt8).toArray] do
      throw (IO.userError s!"sparse move {cap}/{mask}/{first}/{stop}/{dest}: {repr report}")
    checked := checked + 1
  IO.println s!"{checked} Reference shapes and balanced mandatory owners"
