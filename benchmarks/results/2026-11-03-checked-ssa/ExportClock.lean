-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Native
open Vive

@[noinline] private def renderBytes (p : Core.Checked) (entry : String) : Frontend.Result Nat := do
  let emit ← Compiler.exporter p ["vive_probe"] [] []
  return (← emit entry "vive_probe" .external).code.utf8ByteSize

def main (args : List String) : IO Unit := do
  let [path, entry, count] := args | throw (IO.userError "expected SOURCE ENTRY ROUNDS")
  let some rounds := count.toNat? | throw (IO.userError count)
  let mut total : Array Nat := #[0, 0, 0, 0]
  let mut bytes := 0
  for _ in [:rounds] do
    let a ← IO.monoNanosNow
    let files ← Source.load path
    let b ← IO.monoNanosNow
    let decls ← IO.ofExcept (Frontend.declarations (← IO.ofExcept files.modules))
    let c ← IO.monoNanosNow
    let p ← IO.ofExcept (Core.check decls.program)
    let d ← IO.monoNanosNow
    let size ← IO.ofExcept (renderBytes p entry)
    let e ← IO.monoNanosNow
    total := total.zipWith (· + ·) #[b-a, c-b, d-c, e-d]
    bytes := bytes + size
  IO.println (String.intercalate " " ((total.push bytes).toList.map toString))
