import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def natural (s : String) : IO Nat :=
  s.toNat?.elim (throw (IO.userError s)) pure

def main (args : List String) : IO Unit := do
  let [src,cases] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load src
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [input,result] := line.splitOn " " | throw (IO.userError line)
    let values ← (if input == "-" then pure [] else (input.splitOn ",").mapM natural)
    let bytes := ByteArray.mk (values.toArray.map Nat.toUInt8)
    for entry in ["dedup_words", "dedup_owners"] do
      let (r,views) ← IO.ofExcept <| runHostObserved p entry [.bytes bytes] 1000000
      unless r.ok && r.fault.isNone && r.outputs == [("result",(← natural result).toUInt64)] &&
          views.map ByteArray.data == #[bytes.data] do
        throw (IO.userError s!"{entry}: {line}: {repr r}")
  let samples ← Vive.Compiler.load "bench/vector-dedup/samples.vive"
  let (r,_) ← IO.ofExcept <| runHostObserved samples "dedup_samples" [.word 12] 1000000
  unless r.ok && r.fault.isNone && r.outputs == [("result",8)] do
    throw (IO.userError s!"dedup_samples returned {repr r}")
