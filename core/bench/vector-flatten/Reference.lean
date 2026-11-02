import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected a row-vector source and a case tape")
  let program ← Vive.Compiler.load source
  let mut total := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let fields ← (line.splitOn " ").mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let width :: n :: cap :: bad :: deny :: ok :: result :: _attempts :: frame ← pure fields
      | throw (IO.userError "bad row-vector history")
    let bytes := ByteArray.mk (Array.replicate 48 0)
    let inputs := .mutbytes bytes :: [width,n,cap,bad].map (fun x => HostInput.word x.toUInt64)
    let policy : RunPolicy := {denyAttempt := if deny == 18446744073709551615 then none else some deny}
    let (report, frames) ← IO.ofExcept (runHostObserved program "flatten_case" inputs 2000000 policy)
    let mut expected := ByteArray.empty
    for value in frame do
      for i in [:8] do expected := expected.push ((value >>> (8*i)).toUInt8)
    unless report.fault.isNone && report.ok == (ok == 1) &&
        report.word == (if ok == 1 then some result.toUInt64 else none) &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        frames.map ByteArray.data == #[expected.data] do
      throw (IO.userError s!"row width or ownership disagreement {fields.take 8}: {repr report}")
    total := total+1
  IO.println s!"{total} complete typed-row frames"
