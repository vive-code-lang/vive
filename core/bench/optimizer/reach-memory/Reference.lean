import Vive.BufferExport
import Vive.SourceFiles

open Vive

/-- Run the unoptimized image from the same private input copy as the C ABI. -/
def main (args : List String) : IO Unit := do
  let path :: inputs := args | throw (IO.userError "missing source")
  let program ← IO.ofExcept (LowLevel.compileDocument (← readSource path))
  let entry ← IO.ofExcept (BufferExport.check program "probe")
  let turn : Language.Turn Standard.Event := ⟨[], true, (true,true), 1, ⟨some ⟨true,true⟩, false⟩⟩
  for input in inputs do
    let mut words : Array Vive.System.Word := #[]
    unless input.isEmpty do
      for field in input.splitOn "," do
        let some n := field.toNat? | throw (IO.userError s!"invalid word {field}")
        words := words.push n.toUInt64
    let some (state, _) := Language.run (Standard.runtime 1 Standard.ticket) program.image
      (.active entry.procId 0 (entry.initial words)) entry.grants.shared (List.replicate 64 turn)
      | throw (IO.userError "raw machine fault")
    let some (ok, localState) := state.result? | throw (IO.userError "probe did not return")
    let some word := Vive.System.getWord? localState.1.1 1 | throw (IO.userError "missing result")
    IO.println (if ok then toString word else "err")
