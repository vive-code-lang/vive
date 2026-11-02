import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def natural (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  let mut observed := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let n :: cap :: m :: first :: count :: result :: raw ← (line.splitOn " ").mapM natural
      | throw (IO.userError "invalid append case")
    let offset := (n+m)*8
    let input : ByteArray := ⟨((raw.take offset).map Nat.toUInt8).toArray⟩
    let image : ByteArray := ⟨Array.replicate ((cap+m)*8) 255⟩
    let args := .bytes input :: .mutbytes image :: [n,cap,m,first,count].map (fun v => HostInput.word v.toUInt64)
    let (report,memory) ← IO.ofExcept (runHostObserved p "append_case" args 100000)
    unless report.ok && report.word == some result.toUInt64 && report.fault.isNone &&
        report.elementsHeld == 0 && report.ownersCreated == 0 &&
        memory.map ByteArray.data == #[input.data,((raw.drop offset).map Nat.toUInt8).toArray] do
      throw (IO.userError s!"append {n}/{cap} from {m} at {first}+{count}: {repr report}")
    observed := observed + 1
  IO.println s!"{observed} exact source/destination images"
