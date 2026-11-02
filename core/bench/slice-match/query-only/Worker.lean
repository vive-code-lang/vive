import Vive.Core.Check
import Vive.Core.KeyLower
import Vive.Compiler.Load

open Vive.Core

/-- Resolve the specialization of the checked benchmark procedure used by
    this actual native root. The generated unit remains byte-for-byte intact. -/
def main (args : List String) : IO Unit := do
  let [path, entry, callee] := args | throw (IO.userError "expected source, root and callee")
  let input ← Vive.Source.load path
  let p ← IO.ofExcept (Vive.Compiler.fromFiles input)
  let some decl := p.procs.find? (fun x => x.decl.name == callee)
    | throw (IO.userError s!"unknown source procedure {callee}")
  let lowered ← IO.ofExcept (lowerKeys p entry)
  let [( _, index)] := lowered.procs.zipIdx.filter (fun x => x.1.decl.location == decl.decl.location)
    | throw (IO.userError s!"expected one reachable specialization of {callee}")
  IO.println s!"vv_p_{index}"
