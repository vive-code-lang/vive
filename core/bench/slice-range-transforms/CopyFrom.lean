import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected scalar source and cases")
  let p ← Vive.Compiler.load source
  let mut observations := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let words ← (line.splitOn " ").mapM (fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok))
    let n :: cap :: m :: lo :: count :: first :: stop :: code :: bytes := words
      | throw (IO.userError "incomplete copy case")
    let size := (n+m)*8
    let input : ByteArray := ⟨((bytes.take size).map Nat.toUInt8).toArray⟩
    let init : ByteArray := ⟨Array.replicate ((cap+m)*8) 255⟩
    let args := .bytes input :: .mutbytes init :: [n,cap,m,lo,count,first,stop].map (fun k => HostInput.word k.toUInt64)
    let (report, memory) ← IO.ofExcept (runHostObserved p "copy_case" args 100000)
    unless report.ok && report.fault.isNone && report.word == some code.toUInt64 &&
        report.elementsHeld == 0 && memory.map ByteArray.data == #[input.data,((bytes.drop size).map Nat.toUInt8).toArray] do
      throw (IO.userError s!"copy {lo}+{count} into {first}..{stop}: {repr report}")
    observations := observations + 1
  IO.println s!"{observations} complete scalar copy images"
