import Vive.Values.CLI
open Vive.Values
def main : List String → IO Unit
  | [file, entry] => do
    let original ← IO.ofExcept <| check (← readProgram file)
    let selected ← IO.ofExcept <| lowerKeys original entry
    for (proc, index) in selected.procs.zipIdx do
      IO.println s!"{index} {proc.decl.name} {proc.decl.location}"
  | _ => throw <| IO.userError "expected module and entry"
