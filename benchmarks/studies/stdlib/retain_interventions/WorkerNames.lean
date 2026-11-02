import Vive.Values.Check
import Vive.Values.KeyLower
import Vive.Values.Syntax

open Vive.Values

def main (args : List String) : IO Unit := do
  let [path, entry] := args | throw (IO.userError "expected source and root")
  let input ← readInput path
  let p ← IO.ofExcept (parseProgram input.texts >>= check)
  let lowered ← IO.ofExcept (lowerKeys p entry)
  for (proc, index) in lowered.procs.zipIdx do
    let original := p.procs.filter (fun x => x.decl.location == proc.decl.location)
    let names := String.intercalate "," (original.map (fun x => x.decl.name))
    IO.println s!"vv_p_{index}\t{names}\t{reprStr proc.decl.location}"
