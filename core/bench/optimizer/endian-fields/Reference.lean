import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def word (text : String) : IO UInt64 := do
  let some n := text.toNat? | throw (IO.userError text)
  return n.toUInt64

private def bytes (text : String) : IO ByteArray := do
  if text == "-" then return ⟨#[]⟩
  return ⟨← (text.splitOn ",").toArray.mapM fun b => do return (← word b).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected a source file and cases")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let [name,before,offset,value,out,after] := row.splitOn " " | throw (IO.userError row)
    let data ← bytes before
    let reading := name.startsWith "read_"
    let view := if reading then HostInput.bytes data else HostInput.mutbytes data
    let value ← word value
    let inputs := [view,.word (← word offset)] ++ (if reading then [] else [.word value])
    let expected ← if out == "-" then pure [] else do pure [← word out]
    let (r,memory) ← IO.ofExcept (runHostObserved p name inputs)
    unless r.fault.isNone && r.ok == !expected.isEmpty && r.outputs.map Prod.snd == expected &&
        memory.map ByteArray.data == #[(← bytes after).data] do throw (IO.userError row)
    count := count + 1
  IO.println s!"Core machine matched {count} field results and full buffers"
