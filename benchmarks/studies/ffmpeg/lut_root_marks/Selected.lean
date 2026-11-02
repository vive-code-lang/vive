import Vive.Values.Check
import Vive.Values.Syntax
import Vive.Values.Optimize.FixedGroups.Preflight

open Vive.Values

def main (args : List String) : IO Unit := do
  let [list] := args | throw (IO.userError "expected input manifest")
  for line in (← IO.FS.readFile list).trim.splitOn "\n" do
    let [label,file,body] := line.splitOn "\t" | throw (IO.userError "bad input")
    let checked ← IO.ofExcept <| check (← readProgram file)
    let some proc := checked.procs.find? (·.decl.name == body) | throw (IO.userError body)
    let fields := FixedGroups.Preflight.analyze proc
    let mut selections := #[]
    for h : pc in [:proc.code.size] do
      match proc.code[pc] with
      | .step (.byteLoad _ view (.reg index) layout) .. | .step (.byteStore view (.reg index) _ layout) .. =>
        if fields.any (·.admits pc view index layout.bytes) then selections := selections.push pc
      | _ => pure ()
    IO.println <| String.intercalate "\t" [label,toString fields.length,String.intercalate "," (selections.toList.map toString)]
