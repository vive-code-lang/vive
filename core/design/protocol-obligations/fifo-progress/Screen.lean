-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import GroupEmit
import Vive.Compiler.Load
import Vive.Core.KeyLower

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
      let model ← if (program.findProc? "main").isSome then IO.ofExcept (program.reachable "main" >>= FifoProgress.Client.prepare) else pure none
      let some client := model | do
        if emit then throw <| IO.userError "outside the System progress profile"
        IO.println s!"{file}\toutside the System progress profile"
        continue
      if emit then
        let result := if group then FifoGroup.emitGroup client n else FifoProgress.emitBounded client n
        IO.println (← IO.ofExcept result)
      else
        let result := if group then (FifoGroup.check client.model client.entry n).describe n else (FifoProgress.check client.model client.entry n).describe n
        IO.println s!"{file}\t{result}"
    return (0 : UInt32)
  catch e =>
    IO.eprintln (toString e)
    return (1 : UInt32)
