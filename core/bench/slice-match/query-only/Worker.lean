import Vive.Values.Check
import Vive.Values.KeyLower
import Vive.Values.Syntax

open Vive.Values

/-- Resolve the specialization of the checked benchmark procedure used by
    this actual native root. The generated unit remains byte-for-byte intact. -/
def main (args : List String) : IO Unit := do
  let [path, entry, callee] := args | throw (IO.userError "expected source, root and callee")
  let input ← readInput path
  let p ← IO.ofExcept (parseProgram input.texts >>= check)
  let some decl := p.procs.find? (fun x => x.decl.name == callee)
    | throw (IO.userError s!"unknown source procedure {callee}")
  let lowered ← IO.ofExcept (lowerKeys p entry)
  let [( _, index)] := lowered.procs.zipIdx.filter (fun x => x.1.decl.location == decl.decl.location)
    | throw (IO.userError s!"expected one reachable specialization of {callee}")
  IO.println s!"vv_p_{index}"
