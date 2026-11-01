import Vive.Compiler.Reference

open Vive

def main (args : List String) : IO UInt32 := do
  let cmd :: path :: flags := args | IO.eprintln "usage: vive (check | check-exe | run) FILE [flags]"; return 2
  unless cmd == "run" || ((cmd == "check" || cmd == "check-exe") && flags.isEmpty) do
    IO.eprintln "usage: vive (check | check-exe | run) FILE [flags]"; return 2
  try
    let program ← Compiler.load path
    let result : Frontend.Result String := do
      match cmd with
      | "check" => pure program.description
      | "check-exe" => program.checkExecutable; return "checked executable entry and exits"
      | _ => program.reference flags
    IO.println (← IO.ofExcept result)
    return 0
  catch err => IO.eprintln (toString err); return 1
