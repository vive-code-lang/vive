import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

private def decode (s : String) : IO Nat := IO.ofExcept <|
  s.toNat?.elim (.error s!"invalid integer {s}") Except.ok

def main (args : List String) : IO Unit := do
  let [src, corpus] := args | throw (IO.userError "expected source and owner tape")
  let p ← Vive.Compiler.load src
  let mut checked := 0
  for line in (← IO.FS.readFile corpus).trim.splitOn "\n" do
    let nums ← (line.splitOn " ").mapM decode
    let inputs := .mutbytes ⟨Array.replicate 192 255⟩ ::
      (nums.take 7).map (fun n => HostInput.word n.toUInt64)
    let deny := nums[7]!
    let policy : RunPolicy := { denyAttempt := if deny == 0 then none else some (deny-1) }
    let ok := nums[8]! == 1
    let output := nums.drop 9
    let mut bytes := ByteArray.empty
    for tag in output.drop 1 do
      for shift in [:8] do bytes := bytes.push ((tag >>> (8*shift)).toUInt8)
    let image := bytes.data ++ Array.replicate (192-bytes.size) 255
    let (r,images) ← IO.ofExcept (runHostObserved p "held_trace" inputs 1000000 policy)
    unless r.ok == ok && r.fault.isNone && r.word == output.head?.map Nat.toUInt64 &&
           r.elementsHeld == 0 && r.ownersCreated == r.ownersReleased.size &&
           images.map ByteArray.data == #[image] do
      throw (IO.userError s!"mandatory slice clone {nums.take 9}: {repr r}")
    checked := checked+1
  IO.println s!"{checked} Reference histories with original and cloned owners settled"
