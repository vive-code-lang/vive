import Vive.Core.Reference.Primitive
import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

#print axioms Reference.octetLoad_refuses_past_slice
#print axioms Reference.octetSearch_hit
#print axioms Reference.octetFind_absent

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let source :: tape :: rest := args | throw (IO.userError "expected octet source and tape")
  let entry := rest.headD "field"
  let program ← Vive.Compiler.load source
  let mut total := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let start :: skip :: count :: atByte :: layout :: ok :: value :: raw ← (line.splitOn " ").mapM number
      | throw (IO.userError "incomplete octet field frame")
    let bytes := ByteArray.mk (raw.map Nat.toUInt8).toArray
    let input := HostInput.bytes bytes :: ([start, skip, count, atByte, layout].map (HostInput.word ∘ Nat.toUInt64))
    let (report, frames) ← IO.ofExcept (runHostObserved program entry input 3000000 {})
    let expected := if ok == 1 then some value.toUInt64 else none
    unless report.ok == (ok == 1) && report.word == expected && report.fault.isNone &&
      report.elementsHeld == 0 && frames.map ByteArray.data == #[bytes.data] do
      throw (IO.userError s!"octet field frame {total}: {repr report}")
    total := total+1
  IO.println s!"{total} complete octet {entry} frames"
