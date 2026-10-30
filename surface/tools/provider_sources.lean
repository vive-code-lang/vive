import Vive.Values.Syntax
import Lean.Data.Json.FromToJson

/- Identity evidence only. Checked declarations come from provider_snapshot;
   this reply can justify their reuse only when every path and byte matches. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: provider_sources FILE"; return 2
  try
    let origin ← IO.FS.realPath path
    let input ← Vive.Values.readInput origin
    IO.println (Lean.Json.mkObj [
      ("version", Lean.toJson (1 : Nat)),
      ("entry", Lean.toJson origin.toString),
      ("sources", Lean.toJson input.texts)]).compress
    return (0 : UInt32)
  catch error =>
    IO.eprintln error.toString
    return 1
