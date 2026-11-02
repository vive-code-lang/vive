import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  (s.toNat?).elim (throw (IO.userError s)) pure

private def byteArray (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨← (s.splitOn ",").toArray.mapM fun v => do return (← number v).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [kind, data, queryBytes, a, an, b, bn, deny, ok, expected] := line.splitOn " "
      | throw (IO.userError line)
    let bytes ← byteArray data
    let pre ← byteArray queryBytes
    let input ← if kind == "0" then do
      let words ← [a,an,b,bn].mapM fun s => do return HostInput.word (← number s).toUInt64
      pure (.bytes bytes :: words)
    else pure [.bytes bytes, .bytes pre, .word (← number a).toUInt64]
    let denial := deny.toNat?
    let (report, views) ← IO.ofExcept <| runHostObserved p (if kind == "0" then "packed_case" else "prefix_map")
      input 1500000 { denyAttempt := denial }
    let good := ok == "1"
    let value ← number expected
    let wanted := if good then [("result", value.toUInt64)] else []
    let buffers := if kind == "0" then #[bytes] else #[bytes,pre]
    unless report.fault.isNone && report.ok == good && report.outputs == wanted && views.map ByteArray.data == buffers.map ByteArray.data do
      throw (IO.userError s!"{line}: {repr report}")
