import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def word (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError s)
  return n.toUInt64

private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨← (s.splitOn ",").toArray.mapM fun v => do return (← word v).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected a source file and cases")
  let program ← Vive.Compiler.load source
  let mut count := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let [name,initial,start,stop,value,result,after] := row.splitOn " " | throw (IO.userError row)
    let data ← bytes initial
    let writes := name == "fill_range" || name == "fill_pairs"
    let view := if writes then HostInput.mutbytes data else HostInput.bytes data
    let value ← word value
    let inputs := [view,.word (← word start),.word (← word stop)] ++
      (if writes then [.word value] else [])
    let expected ← if result == "-" then pure [] else do pure [← word result]
    let (r,memory) ← IO.ofExcept (runHostObserved program name inputs)
    unless r.fault.isNone && r.ok == !expected.isEmpty && r.outputs.map Prod.snd == expected &&
        memory.map ByteArray.data == #[(← bytes after).data] do
      throw (IO.userError row)
    count := count + 1
  IO.println s!"Core machine matched {count} byte-loop results and complete buffers"
