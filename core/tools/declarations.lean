import Vive.Values.Declarations

def main (args : List String) : IO UInt32 := do
  let query : IO Vive.Values.Declarations.Interface ← match args with
    | [path] => pure (Vive.Values.Declarations.fromFile path)
    | ["--within", path] => pure (Vive.Values.Declarations.withinFile path)
    | _ => IO.eprintln "usage: declarations [--within] FILE"; return 2
  try
    let iface ← query
    IO.println (Lean.toJson iface).compress
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
