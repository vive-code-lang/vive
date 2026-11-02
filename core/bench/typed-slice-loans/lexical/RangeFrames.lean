import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [src,tape] := args | throw (IO.userError "expected source and tape")
  let p ← Vive.Compiler.load src
  let mut count := 0
  for row in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let fields ← (row.splitOn " ").mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let kind :: n :: first :: width :: expected := fields | throw (IO.userError "bad frame")
    let entry := if kind == 0 then "range_words" else "range_owners"
    let frame : ByteArray := ⟨Array.replicate ((n+1)*8+8) 255⟩
    let inputs := [n,first,width].map (fun v => HostInput.word v.toUInt64) ++ [.mutbytes frame]
    let (report,observed) ← IO.ofExcept (runHostObserved p entry inputs 2000000)
    let mut bytes := ByteArray.empty
    for word in expected do
      for shift in [:8] do bytes := bytes.push ((word >>> (8*shift)).toUInt8)
    unless report.ok && report.fault.isNone && report.word == some (n+1).toUInt64 &&
           report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
           observed.map ByteArray.data == #[bytes.data ++ Array.replicate 8 255] do
      throw (IO.userError s!"{entry} {n} {first} {width}: {repr report}")
    count := count+1
  IO.println s!"{count} complete reversal frames"
