import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) := (s.toNat?).elim (throw (IO.userError s)) (pure (f := IO))

private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨← (s.splitOn ",").toArray.mapM fun b => do return (← number b).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [name, keys, query, offset, width, reserve, deny, ok, result, after] := line.splitOn " "
      | throw (IO.userError line)
    let keys ← bytes keys
    let query ← bytes query
    let after ← bytes after
    let words ← [offset,width,reserve].mapM fun s => do return HostInput.word (← number s).toUInt64
    let (input, expected) := if name == "window_hash" then
      ([HostInput.bytes query] ++ words.take 2, #[query])
      else ([HostInput.bytes keys, .mutbytes query] ++ words, #[keys, after])
    let (report, views) ← IO.ofExcept <| runHostObserved p name input 1500000 { denyAttempt := deny.toNat? }
    let wanted ← number result
    let output := if ok == "1" then [("result", wanted.toUInt64)] else []
    unless report.fault.isNone && report.ok == (ok == "1") && report.outputs == output &&
        views.map ByteArray.data == expected.map ByteArray.data do throw (IO.userError s!"{line}: {repr report}")
