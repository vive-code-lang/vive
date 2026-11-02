import Vive.Values.KeyLower

open Vive.Values

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected a checked source path")
  let checked ← IO.ofExcept <| check (← readProgram source)
  let lowered ← IO.ofExcept <| lowerKeys checked "bound_sweep"
  for name in ["tree_probe_ref","btree_bound"] do
    let some original := checked.procs.find? (·.decl.name == name) | throw (IO.userError name)
    let [(worker,i)] := lowered.procs.zipIdx.filter (·.1.decl.location == original.decl.location) |
      throw (IO.userError s!"expected one specialized {name}")
    let node := original.decl.labels.lookup "node" >>= fun pc =>
      worker.decl.labels.lookup s!"block_{pc}"
    IO.println s!"{name} {i} {node.getD 0}"
