import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected source and traces")
  let prog ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let xs ← (line.splitOn " ").mapM fun s => IO.ofExcept (s.toNat?.elim (.error s) Except.ok)
    let n :: mode :: prune :: lo :: hi :: bounds :: mask :: limit :: api :: denied :: ok :: expected := xs
      | throw (IO.userError "invalid trace")
    let frame : ByteArray := ⟨Array.replicate ((3+3*n)*8+8) 255⟩
    let inputs := [n,mode,prune,lo,hi,bounds,mask,limit,api].map (fun x => HostInput.word x.toUInt64)
                  ++ [.mutbytes frame]
    let policy : RunPolicy := { denyAttempt := if denied == 1000000 then none else some denied }
    let (r, images) ← IO.ofExcept (runHostObserved prog "mutable_image" inputs 3000000 policy)
    let mut bytes := ByteArray.empty
    for v in expected do
      for shift in [:8] do bytes := bytes.push ((v >>> (8*shift)).toUInt8)
    let result := bytes.data ++ Array.replicate (frame.size - bytes.size) 255
    unless r.fault.isNone && r.ok == (ok == 1) &&
        r.word == (if ok == 1 then some expected.length.toUInt64 else none) &&
        images.map ByteArray.data == #[result] && r.elementsHeld == 0 &&
        r.ownersCreated == r.ownersReleased.size do throw (IO.userError s!"{xs.take 11}: {repr r}")
    count := count+1
  IO.println s!"{count} complete mutable map frames"
