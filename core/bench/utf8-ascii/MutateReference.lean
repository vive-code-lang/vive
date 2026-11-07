import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def num (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

private def bytes (raw : List Nat) : ByteArray := ⟨(raw.map Nat.toUInt8).toArray⟩

def main (args : List String) : IO Unit := do
  let [source,tape] := args | throw (IO.userError "expected the checked buyer and Rust tape")
  let program ← Vive.Compiler.load source
  let entry ← IO.ofExcept (prepareHostEntry program "ascii_case_history")
  let mut total := 0
  let mut denied := 0
  for rawLine in (← IO.FS.lines tape) do
    let line := rawLine.trim
    let lo :: hi :: mode :: full :: n :: failure :: ok :: accepted :: size :: cap :: raw ←
        (line.splitOn " ").mapM num | throw (IO.userError "invalid case")
    unless raw.length == n*3 do throw (IO.userError "truncated byte transcript")
    let src := bytes (raw.take n)
    let original := bytes ((raw.drop n).take n)
    let output := bytes (raw.drop (2*n))
    let inputs := [.bytes src,.mutbytes ⟨Array.replicate n 165⟩,.mutbytes ⟨Array.replicate n 90⟩,
                   .word lo.toUInt64,.word hi.toUInt64,.word mode.toUInt64,.word full.toUInt64]
    let policy : RunPolicy := {denyAttempt := if failure == 0 then none else some (failure-1)}
    let (report,observed) ← IO.ofExcept (entry.runObserved inputs 500000 policy)
    let wanted := if ok == 0 then [] else [accepted.toUInt64,size.toUInt64,cap.toUInt64]
    unless report.ok == (ok != 0) && report.outputs.map Prod.snd == wanted &&
        observed.map ByteArray.data == #[src.data,original.data,output.data] &&
        report.elementsHeld == 0 && report.ownersCreated == report.ownersReleased.size && report.fault.isNone do
      throw (IO.userError s!"failed {lo} {hi} {mode} {full} {failure}: {repr report}")
    total := total+1
    if failure != 0 then denied := denied+1
  IO.println s!"{total} Rust transcript cases, including {denied} denied allocations"
