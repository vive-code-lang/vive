import Vive.Core.Check
import Vive.Core.KeyLower
import Vive.Compiler.Load

open Vive.Core

/-- Resolve the specialization of the checked benchmark procedure used by
    this actual native root. The generated unit remains byte-for-byte intact. -/
def main (args : List String) : IO Unit := do
  let path :: entry :: first :: rest := args | throw (IO.userError "expected source, root and callees")
  let input ← Vive.Source.load path
  let p ← IO.ofExcept (Vive.Compiler.fromFiles input)
  let lowered ← IO.ofExcept (lowerKeys p entry)
  let workers := lowered.procs.zipIdx
  for callee in first :: rest do
    let some decl := p.findProc? callee
      | throw (IO.userError s!"unknown source procedure {callee}")
    let [(_, index)] := workers.filter (fun x => x.1.decl.location == decl.decl.location)
      | throw (IO.userError s!"expected one reachable specialization of {callee}")
    IO.println s!"vv_p_{index}"
