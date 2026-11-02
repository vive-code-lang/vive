import Vive.Core.HostOwnedExport
open Vive.Core

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected owning source")
  let parsed ← ((·.program) <$> Vive.Frontend.load source)
  let checked ← IO.ofExcept (HostOwned.bind parsed [] >>= check)
  let program ← IO.ofExcept (lowerKeys checked "words_cached_child")
  let names := program.procs.map (·.decl.name)
  let some projection := parsed.procs.find? (·.name == "tagged_key") | throw (IO.userError "missing tagged_key")
  let some issued := program.procs.find? (fun p => p.decl.location == projection.location && p.decl.origin == projection.origin)
    | throw (IO.userError "missing lowered projection")
  IO.println (Native.procName "vv_" names issued.decl.name)
