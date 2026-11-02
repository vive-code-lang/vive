import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,examples] := args | throw (IO.userError "expected source and observed entries")
  let p ← Vive.Compiler.load source
  let mut checked := 0
  for line in (← IO.FS.readFile examples).trim.splitOn "\n" do
    let cap :: n :: salt :: limit :: mode :: change :: seen :: image ← (line.splitOn " ").mapM number
      | throw (IO.userError "invalid map case")
    let destination : ByteArray := ⟨Array.replicate (16*n) 255⟩
    let args : List HostInput := .mutbytes destination :: [cap,n,salt,limit,mode,change].map (fun w => .word w.toUInt64)
    let (report,memory) ← IO.ofExcept (runHostObserved p "edited" args 1000000)
    unless report.ok && report.word == some seen.toUInt64 && report.fault.isNone &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size &&
        memory.map ByteArray.data == #[(image.map Nat.toUInt8).toArray] do
      throw (IO.userError s!"map {cap} {n} {salt} {limit} {mode} {change}: {repr report}")
    checked := checked+1
  IO.println s!"{checked} reference outcomes with exact visit order and final payloads"
