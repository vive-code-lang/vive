import Vive.Values.KeyLower
import Vive.Values.Syntax

open Vive.Values

/-- The native emitter numbers the checked, entry-specialized procedure list.
    Use that same list for the diagnostic build's function-entry probe. -/
def main : List String → IO Unit
  | [file, entry, leaf] => do
    let src ← readProgram file
    let p ← IO.ofExcept (check src >>= (lowerKeys · entry))
    for (proc, index) in p.procs.zipIdx do
      if proc.decl.origin == leaf then
        IO.println s!"vv_p_{index}"
        IO.println proc.decl.origin
  | _ => throw (IO.userError "expected source, registered entry, and imported leaf path")
