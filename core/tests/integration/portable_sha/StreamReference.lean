import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [file, worker] := args | throw (IO.userError "expected source and worker")
  let p ← Vive.Compiler.load file
  let entry ← IO.ofExcept (prepareHostEntry p worker)
  for (size, count, length) in [(103,0,128),(104,0,63),(104,0,64),(104,0,128),
      (105,0,193),(137,13,193),(104,63,129),(104,0x1fffffffffffffff,1)] do
    let context : ByteArray := ⟨(List.range size |>.map fun i =>
      if 32 ≤ i && i < 40 then (count >>> (8*(39-i))).toUInt8 else (17*i+23).toUInt8).toArray⟩
    let input : ByteArray := ⟨(List.range length |>.map fun i => (29*i+7).toUInt8).toArray⟩
    let (result, memory) ← IO.ofExcept <| entry.runObserved [.mutbytes context,.bytes input] 200000
    let [output, source] := memory.toList | throw (IO.userError "expected two byte regions")
    unless result.fault.isNone && source.data == input.data do throw (IO.userError "unexpected fault or input write")
    IO.println s!"{size} {count} {length} {result.ok} {String.intercalate "," (output.data.toList.map toString)}"
