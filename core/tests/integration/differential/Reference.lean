-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Compiler.Load

open Vive.Compiler

/-- Run a corpus against one admission using the checked host-call ABI. -/
def main (args : List String) : IO Unit := do
  let [path,root] := args | throw (IO.userError "expected a source file and a root")
  let program ← load path
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let inputs ← IO.ofExcept ((Lean.Json.parse line).bind (Lean.fromJson? (α := List String)))
    let abi ← IO.ofExcept (HostCall.prepare program root inputs)
    IO.println (← IO.ofExcept (abi.reference program root)).compress
