import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected source and Rust records")
  let prog ← Vive.Compiler.load source
  let mut checked := 0
  for line in (← IO.FS.readFile cases).trim.splitOn "\n" do
    let n :: lo :: hi :: style :: family :: state :: nitems :: tail ← (line.splitOn " ").mapM number
      | throw (IO.userError "malformed Rust sample")
    let src : ByteArray := ⟨((tail.take n).map Nat.toUInt8).toArray⟩
    let expected := ((tail.drop n).map Nat.toUInt8).toArray
    let dst : ByteArray := ⟨Array.replicate (16*n+1) 165⟩
    for denied in [false,true] do
      let allocator := state != 0 && n != 0
      let ok := state == 2 && !(denied && allocator)
      let policy : RunPolicy := { denyAttempt := if denied then some 0 else none }
      let (result,memory) ← IO.ofExcept (runHostObserved prog "iterate" [.bytes src,.mutbytes dst,
        .word lo.toUInt64,.word hi.toUInt64,.word style.toUInt64,.word family.toUInt64] 500000 policy)
      let written := if ok then expected ++ Array.replicate (dst.size-expected.size) 165 else dst.data
      unless result.ok == ok && result.word == (if ok then some nitems.toUInt64 else none) &&
          result.fault.isNone && result.allocationsAttempted == (if allocator then 1 else 0) &&
          result.ownersCreated == result.ownersReleased.size && result.elementsHeld == 0 &&
          memory.map ByteArray.data == #[src.data,written] do
        throw (IO.userError s!"iterator {lo} {hi} {style} {family} {state} {repr result}")
      checked := checked+1
  IO.println s!"{checked} reference iterator outcomes with exact byte streams"
