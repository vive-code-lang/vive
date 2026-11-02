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
    let [name,before,second,offset,value,out,after] := row.splitOn " " | throw (IO.userError row)
    let data ← bytes before
    let expected ← if out == "-" then pure [] else do pure [← word out]
    let (inputs,regions) ← match name with
      | "copy_row_bench" => do
        let dest ← bytes second
        pure ([HostInput.bytes data,.mutbytes dest], #[data.data,(← bytes after).data])
      | "fill16" => do
        pure ([HostInput.mutbytes data,.word (← word offset),.word (← word value)], #[(← bytes after).data])
      | "redirected" => do
        pure ([HostInput.bytes data,.word (← word offset),.word (← word value)], #[data.data])
      | "underflow" => do
        pure ([HostInput.bytes data,.word (← word offset)], #[data.data])
      | "limited" | "changed_limit" | "changed_cursor" | "copied_limit" => do
        pure ([HostInput.bytes data,.word (← word offset)], #[data.data])
      | _ => throw (IO.userError name)
    let (r,memory) ← IO.ofExcept (runHostObserved p name inputs)
    unless r.fault.isNone && r.ok == !expected.isEmpty && r.outputs.map Prod.snd == expected &&
        memory.map ByteArray.data == regions do throw (IO.userError row)
    count := count + 1
  IO.println s!"Core matched {count} full result and byte-region frames"
