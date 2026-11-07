import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def num (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected source and Rust cases")
  let p ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry p "ascii_pair")
  let mut successes := 0
  let mut denials := 0
  for rawLine in (← IO.FS.lines tape) do
    let line := rawLine.trim
    let gold :: a0 :: a1 :: b0 :: b1 :: alias :: n :: m :: raw ← (line.splitOn " ").mapM num
      | throw (IO.userError "invalid Rust case")
    unless raw.length == n+m do throw (IO.userError "truncated input")
    let a : ByteArray := ⟨((raw.take n).map Nat.toUInt8).toArray⟩
    let b : ByteArray := ⟨((raw.drop n).map Nat.toUInt8).toArray⟩
    let inputs := [.bytes a,.bytes b,.word a0.toUInt64,.word a1.toUInt64,
                   .word b0.toUInt64,.word b1.toUInt64,.word alias.toUInt64]
    let (report,memory) ← IO.ofExcept (entry.runObserved inputs)
    let expected := if gold == 8 then none else some gold.toUInt64
    unless report.ok == expected.isSome && report.word == expected && report.fault.isNone &&
        report.elementsHeld == 0 && memory.map ByteArray.data == #[a.data,b.data] do
      throw (IO.userError s!"Rust {gold} Reference {repr report}")
    successes := successes+1
    for denied in [:report.allocationsAttempted] do
      let (r,mem) ← IO.ofExcept (entry.runObserved inputs 100000 {denyAttempt := some denied})
      unless !r.ok && r.word.isNone && r.fault.isNone && r.elementsHeld == 0 &&
          mem.map ByteArray.data == #[a.data,b.data] do
        throw (IO.userError s!"allocation {denied} {repr r}")
      denials := denials+1
  IO.println s!"{successes} Rust cases, {denials} allocation denials"
