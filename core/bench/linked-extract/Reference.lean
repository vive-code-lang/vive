import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core
def main (args : List String) : IO Unit := do
  let (src,tape,entry) ← match args with
    | [src,tape] => pure (src,tape,"extract_case")
    | [src,tape,entry] => pure (src,tape,entry)
    | _ => throw (IO.userError "expected source, tape and optional entry")
  let p ← Vive.Compiler.load src
  let mut cases := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let nums ← (line.splitOn " ").mapM (fun field => IO.ofExcept (field.toNat?.elim (.error field) Except.ok))
    let n :: layout :: mask :: halt :: limit :: deny :: ok :: len :: events ← pure nums
      | throw (IO.userError "bad trace")
    let buf : ByteArray := ⟨Array.replicate 640 255⟩
    let input := (.mutbytes buf) :: [n,layout,mask,halt,limit].map (fun x => HostInput.word x.toUInt64)
    let policy : RunPolicy := { denyAttempt := if deny == 999 then none else some deny }
    let (report,observed) ← IO.ofExcept (runHostObserved p entry input 1000000 policy)
    let mut bytes := ByteArray.empty
    for event in events do
      for shift in [:8] do bytes := bytes.push ((event >>> (8*shift)).toUInt8)
    let image := bytes.data ++ Array.replicate (640-bytes.size) 255
    unless report.ok == (ok == 1) && report.word == (if ok == 1 then some len.toUInt64 else none) &&
        report.fault.isNone && report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        observed.map ByteArray.data == #[image] do
      throw (IO.userError s!"{entry} {nums.take 8}: {repr report}")
    cases := cases+1
  IO.println s!"{cases} linked list traces with complete custody and output images"
