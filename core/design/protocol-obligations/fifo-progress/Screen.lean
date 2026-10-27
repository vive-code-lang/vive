-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Emit
import Vive.SourceFiles
import Vive.Values.Syntax

open Vive

def main (args : List String) : IO UInt32 := do
  let (emit, params) := match args with | "emit" :: rest => (true,rest) | _ => (false,args)
  let fuel :: files := params | IO.eprintln "usage: Screen [emit] FUEL FILE..."; return (2 : UInt32)
  let some n := fuel.toNat? | IO.eprintln "fuel must be natural"; return (2 : UInt32)
  if files.isEmpty || (emit && files.length != 1) then
    IO.eprintln "analysis requires one or more files; emission requires exactly one"
    return (2 : UInt32)
  try
    for file in files do
      let src ← Values.readInput file
      if src.usesStorage then
        if emit then throw <| IO.userError s!"{file} is outside the System progress profile"
        IO.println s!"{file}\toutside the System progress profile"
        continue
      let p ← IO.ofExcept <| LowLevel.compileDocument (← readSource file src.texts)
      let e ← IO.ofExcept <| LowLevel.checkExecutable p
      if emit then
        IO.println (← IO.ofExcept (FifoProgress.emitBounded p e n))
      else
        IO.println s!"{file}\t{(FifoProgress.check p e n).describe n}"
    return (0 : UInt32)
  catch e =>
    IO.eprintln (toString e)
    return (1 : UInt32)
