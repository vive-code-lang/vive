import Vive.Values.Declarations

/- The same source texts supply the checked interface and its identity input.
   This adapter executes no provider operation and changes no Core API. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: provider_snapshot FILE"; return 2
  try
    let origin ← IO.FS.realPath path
    let input ← Vive.Values.readInput origin
    match Vive.Values.Declarations.ofSource input.texts with
    | .error diagnostic => IO.eprintln diagnostic; return 65
    | .ok interface =>
      IO.println (Lean.Json.mkObj [
        ("version", Lean.toJson (1 : Nat)),
        ("entry", Lean.toJson origin.toString),
        ("sources", Lean.toJson input.texts),
        ("interface", Lean.toJson interface)]).compress
      return (0 : UInt32)
  catch error =>
    IO.eprintln error.toString
    return 1
