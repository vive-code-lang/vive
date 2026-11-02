import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let nums ← (line.splitOn " ").mapM fun v => IO.ofExcept (v.toNat?.elim (.error v) Except.ok)
    let which :: n :: order :: mask :: halt :: denied :: status :: events ← pure nums
      | throw (IO.userError "bad trace")
    let buf : ByteArray := ⟨Array.replicate ((4*n+4)*8) 255⟩
    let inputs := .mutbytes buf :: [n,order,mask,halt].map (fun v => HostInput.word v.toUInt64)
    let policy : RunPolicy := { denyAttempt := if denied==999 then none else some denied }
    let proc := if which==0 then "map_case" else if which==1 then "set_case" else if which==2 then "held_case" else "held_set_case"
    let (r,images) ← IO.ofExcept (runHostObserved p proc inputs 2000000 policy)
    let mut bytes := ByteArray.empty
    for v in events do
      for s in [:8] do bytes := bytes.push ((v >>> (8*s)).toUInt8)
    let expected := bytes.data ++ Array.replicate (buf.size-bytes.size) 255
    unless r.fault.isNone && r.ok == (status==1) &&
        r.word == (if status==1 then some events.length.toUInt64 else none) &&
        r.elementsHeld == 0 && r.ownersCreated == r.ownersReleased.size && images.map ByteArray.data == #[expected] do
      throw (IO.userError s!"tree {nums.take 7}: {repr r}")
    count := count+1
  IO.println s!"{count} complete ordered retain traces"
