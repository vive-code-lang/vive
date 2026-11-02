import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

/-- Replay the same exact byte ranges, offsets and expected words as the native host. -/
def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [name, data, index, hit, value] := line.splitOn " " | throw (IO.userError line)
    let nat (s : String) : IO Nat := do
      let some n := s.toNat? | throw (IO.userError s)
      return n
    let bytes ← if data == "-" then pure #[] else (data.splitOn ",").toArray.mapM fun b => do
      return (← nat b).toUInt8
    let src := if name.endsWith "_rw" then HostInput.mutbytes ⟨bytes⟩ else HostInput.bytes ⟨bytes⟩
    let (r, views) ← IO.ofExcept <| runHostObserved p name [src, .word (← nat index).toUInt64]
    let want := [("hit", (← nat hit).toUInt64), ("out", (← nat value).toUInt64)]
    unless r.ok && r.outputs == want && views.map ByteArray.data == #[bytes] do
      throw (IO.userError s!"{line}: {repr r}")
