import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source, corpus] := args | throw (IO.userError "expected source and reader corpus")
  let p ← Vive.Compiler.load source
  let old ← IO.ofExcept (prepareHostEntry p "original_reader")
  let new ← IO.ofExcept (prepareHostEntry p "shared_reader")
  let bytes : Array UInt8 := #[0x91, 0xef, 0x47, 0x80, 0x52, 0xda, 0x19, 0x76, 0x08]
  for line in (← IO.FS.readFile corpus).splitOn "\n" do
    if line.isEmpty then continue
    let [some len, some pos, some width] := (line.splitOn " ").map String.toNat? | throw (IO.userError line)
    let inputs := [HostInput.bytes ⟨bytes.extract 0 len⟩, .word pos.toUInt64, .word width.toUInt64]
    let (a, _) ← IO.ofExcept (old.runObserved inputs)
    let (b, _) ← IO.ofExcept (new.runObserved inputs)
    unless a.ok == b.ok && a.outputs == b.outputs && a.fault == b.fault do throw (IO.userError line)
    if a.ok then
      let [("next", next), ("value", field)] := a.outputs | throw (IO.userError line)
      IO.println s!"1 {next} {field}"
    else
      unless a.outputs.isEmpty && a.fault.isNone do throw (IO.userError line)
      IO.println "0 37 41"
