import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.HostOwnedExport
open Vive.Core

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected owning source")
  let checked ← Vive.Compiler.load source (HostOwned.bind · [])
  let program ← IO.ofExcept (lowerKeys checked "words_cached_child")
  let names := program.procs.map (·.decl.name)
  let some projection := checked.findProc? "tagged_key" | throw (IO.userError "missing tagged_key")
  let some issued := program.procs.find? (fun p => p.decl.location == projection.decl.location && p.decl.origin == projection.decl.origin)
    | throw (IO.userError "missing lowered projection")
  IO.println (Native.procName "vv_" (names.idxOf issued.decl.name))
