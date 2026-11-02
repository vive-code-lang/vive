import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected chunk source and Rust case tape")
  let program ← Vive.Compiler.load source
  let mut checked := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let row ← (line.splitOn " ").mapM fun field => IO.ofExcept (field.toNat?.elim (.error field) Except.ok)
    let n :: width :: kind :: pattern :: steps :: fail :: rest :: denial :: ok :: digest :: _attempts :: words ← pure row
      | throw (IO.userError "bad chunk case")
    let buf : ByteArray := ⟨Array.replicate (8*(5+steps+n)) 0⟩
    let inputs := .mutbytes buf :: [n,width,kind,pattern,steps,fail,rest].map (fun v => HostInput.word v.toUInt64)
    let policy : RunPolicy := {denyAttempt := if denial == 18446744073709551615 then none else some denial}
    let (report,frames) ← IO.ofExcept (runHostObserved program "chunk_history" inputs 3000000 policy)
    let mut expected := ByteArray.empty
    for word in words do
      for i in [:8] do expected := expected.push ((word >>> (8*i)).toUInt8)
    unless report.fault.isNone && report.ok == (ok == 1) &&
        report.word == (if ok == 1 then some digest.toUInt64 else none) &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        frames.map ByteArray.data == #[expected.data] do
      throw (IO.userError s!"chunk history {row.take 11}: {repr report}")
    checked := checked+1
  IO.println s!"{checked} mutable chunk histories and complete frames"
