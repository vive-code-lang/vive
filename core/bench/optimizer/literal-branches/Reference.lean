import Vive.Compiler.Load
import Vive.Core.Run
open Vive.Core

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected a program and cases")
  let p ← Vive.Compiler.load source
  let mut n := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let name::expected::inputs := row.splitOn " " | throw (IO.userError row)
    let values := inputs.map fun x => x.toNat!.toUInt64
    let (ok,value) ← IO.ofExcept (runWords p name values)
    let want := expected.toNat?.map Nat.toUInt64
    unless ok == want.isSome && value == want do throw (IO.userError row)
    n := n+1
  IO.println s!"{n} machine outcomes matched"
