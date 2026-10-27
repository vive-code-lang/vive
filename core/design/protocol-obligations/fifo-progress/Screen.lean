-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Progress
import Vive.SourceFiles
import Vive.Values.Syntax

open Vive

def main (args : List String) : IO UInt32 := do
  let fuel :: files := args | IO.eprintln "usage: Screen FUEL FILE..."; return (2 : UInt32)
  let some n := fuel.toNat? | IO.eprintln "fuel must be natural"; return (2 : UInt32)
  try
    for file in files do
      let src ← Values.readInput file
      if src.usesStorage then
        IO.println s!"{file}\toutside the System progress profile"
        continue
      let p ← IO.ofExcept <| LowLevel.compileDocument (← readSource file src.texts)
      let e ← IO.ofExcept <| LowLevel.checkExecutable p
      let verdict := FifoProgress.check p e n
      let result := match verdict with
        | .bounded => s!"bounded within {n} turns"
        | .wait w => s!"wait at proc {w.proc} pc {w.pc}, prefix {w.choices}"
        | .inconclusive => "inconclusive"
      IO.println s!"{file}\t{result}"
    return (0 : UInt32)
  catch e =>
    IO.eprintln (toString e)
    return (1 : UInt32)
