import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid decimal {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected Vive source and Rust cases")
  let prog ← Vive.Compiler.load source
  let mut count := 0
  for line in (← IO.FS.readFile cases).trim.splitOn "\n" do
    let lo :: hi :: mid :: index :: valid :: digest :: raw ← (line.splitOn " ").mapM number
      | throw (IO.userError "expected range, split, index and Rust outcome")
    let bytes : ByteArray := ⟨(raw.map Nat.toUInt8).toArray⟩
    for denied in [false,true] do
      let policy : RunPolicy := { denyAttempt := if denied then some 0 else none }
      let (result, memory) ← IO.ofExcept (runHostObserved prog "views"
        [.bytes bytes,.word lo.toUInt64,.word hi.toUInt64,.word mid.toUInt64,.word index.toUInt64]
        250000 policy)
      let alloc := valid == 1 && !bytes.isEmpty
      let ok := valid == 1 && !(denied && alloc)
      unless result.ok == ok && result.word == (if ok then some digest.toUInt64 else none) &&
          result.fault.isNone && result.allocationsAttempted == (if alloc then 1 else 0) &&
          result.elementsHeld == 0 && result.ownersCreated == result.ownersReleased.size &&
          memory.map ByteArray.data == #[bytes.data] do
        throw (IO.userError s!"views {raw} {lo} {hi} {mid} {index} {denied}: {repr result}")
      count := count + 1
  IO.println s!"{count} reference outcomes for anchored subranges and splits"
