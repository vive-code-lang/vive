-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import GroupEmit
import Vive.Compiler.Program

open Vive

def main (args : List String) : IO UInt32 := do
  let (group, args) := match args with | "group" :: rest => (true,rest) | _ => (false,args)
  let (emit, params) := match args with | "emit" :: rest => (true,rest) | _ => (false,args)
  let fuel :: files := params | IO.eprintln "usage: Screen [group] [emit] FUEL FILE..."; return (2 : UInt32)
  let some n := fuel.toNat? | IO.eprintln "fuel must be natural"; return (2 : UInt32)
  if files.isEmpty || (emit && files.length != 1) then
    IO.eprintln "analysis requires one or more files; emission requires exactly one"
    return (2 : UInt32)
  try
    for file in files do
      let program ← Compiler.load file
      let model ← if (program.graph.findProc? "main").isSome then IO.ofExcept (program.bankEntry? "main") else pure none
      let some p := model | do
        if emit then throw <| IO.userError "outside the System progress profile"
        IO.println s!"{file}\toutside the System progress profile"
        continue
      let e ← IO.ofExcept <| LowLevel.checkExecutable p
      if emit then
        let result := if group then FifoGroup.emitGroup p e n else FifoProgress.emitBounded p e n
        IO.println (← IO.ofExcept result)
      else
        let result := if group then (FifoGroup.check p e n).describe n else (FifoProgress.check p e n).describe n
        IO.println s!"{file}\t{result}"
    return (0 : UInt32)
  catch e =>
    IO.eprintln (toString e)
    return (1 : UInt32)
