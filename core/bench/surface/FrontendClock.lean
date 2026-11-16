-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module
import Lean.Data.Json

/-- Parse and lower all already-loaded files. Count the resulting located instruction
    lines so that the benchmark consumes exactly the output passed to Core admission. -/
@[noinline] private def parseFiles (files : Vive.Source.Files) : Except String Nat := do
  let modules ← files.modules
  return modules.foldl (init := 0) fun total m =>
    m.declarations.foldl (init := total) fun n d => n+d.body.size

def main (args : List String) : IO Unit := do
  let [path, count] := args | throw (IO.userError "expected FILE ROUNDS")
  let some rounds := count.toNat? | throw (IO.userError "expected a round count")
  let input ← IO.mkRef (← Vive.Source.load path)
  let mut trials := #[]
  let mut lines := 0
  for i in [:rounds+1] do
    let files ← input.get
    let start ← IO.monoNanosNow
    lines := ← IO.ofExcept (parseFiles files)
    let elapsed := (← IO.monoNanosNow)-start
    if i != 0 then trials := trials.push elapsed
  IO.println (Lean.Json.mkObj [("lines",Lean.toJson lines),("samples_ns",Lean.toJson trials)]).compress
