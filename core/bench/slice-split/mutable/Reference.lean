import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected mutable split source and case tape")
  let program ← Vive.Compiler.load source
  let mut cases := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let row ← (line.splitOn " ").mapM fun x => IO.ofExcept (x.toNat?.elim (.error x) Except.ok)
    let n :: mask :: kind :: limit :: pattern :: steps :: pf :: vf :: stateful :: denial ::
        ok :: result :: _attempts :: words ← pure row | throw (IO.userError "bad split history")
    let buf : ByteArray := ⟨Array.replicate (8 * words.length) 0⟩
    let inputs := .mutbytes buf :: [n, mask, kind, limit, pattern, steps, pf, vf, stateful].map
      (fun v => HostInput.word v.toUInt64)
    let policy : RunPolicy := {denyAttempt := if denial == 18446744073709551615 then none else some denial}
    let (report, frames) ← IO.ofExcept (runHostObserved program "split_history" inputs 3000000 policy)
    let mut expected := ByteArray.empty
    for word in words do
      for i in [:8] do expected := expected.push ((word >>> (8*i)).toUInt8)
    unless report.fault.isNone && report.ok == (ok == 1) &&
        report.word == (if ok == 1 then some result.toUInt64 else none) &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        frames.map ByteArray.data == #[expected.data] do
      throw (IO.userError s!"mutable split history {row.take 12}: {repr report}")
    cases := cases + 1
  IO.println s!"{cases} mutable split histories and complete frames"
