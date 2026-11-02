import Vive.Compiler.Load
import Vive.Core.KeyLower

open Vive.Core

/-- The native emitter numbers the checked, entry-specialized procedure list.
    Use that same list for the diagnostic build's function-entry probe. -/
def main : List String → IO Unit
  | [file, entry, leaf] => do
    let program ← Vive.Compiler.load file
    let p ← IO.ofExcept (program.reachable entry)
    for (proc, index) in p.procs.zipIdx do
      if proc.decl.origin == leaf then
        IO.println s!"vv_p_{index}"
        IO.println proc.decl.origin
  | _ => throw (IO.userError "expected source, registered entry, and imported leaf path")
