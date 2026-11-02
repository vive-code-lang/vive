import Vive.Compiler.Load
import Vive.Core.Run
import Lean

open Vive.Core Lean

def main (args : List String) : IO UInt32 := do
  let path :: entry :: inputs := args | IO.eprintln "expected source, entry and inputs"; return 2
  let program ← Vive.Compiler.load path
  for input in inputs do
    let some value := input.toNat? | IO.eprintln "expected unsigned input"; return 2
    unless value < 2^64 do throw (IO.userError "word transport exceeded")
    let (result, _) ← IO.ofExcept (runHostObserved program entry [.word value.toUInt64])
    unless result.fault.isNone && result.allocationsAttempted == 0 && result.ownersCreated == 0 &&
        result.ownersReleased.isEmpty && result.elementsHeld == 0 do
      throw (IO.userError "unexpected fault or resource effect")
    IO.println (Json.compress (Json.mkObj [
      ("ok",toJson result.ok),
      ("words",toJson (result.outputs.map fun (_, word) => word.toNat))]))
  return 0
