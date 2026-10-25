import Vive.LowLevelRun

open Vive

private def execute (source cmd : String) (flags : List String) : Frontend.Result String := do
  let p ← StandardFrontend.compile source
  match cmd with
  | "check" => return s!"checked {p.core.length} procedures"
  | "check-exe" => discard <| LowLevel.checkExecutable p; return "checked executable entry and exits"
  | _ => LowLevel.runProgram p (← LowLevel.RunOptions.parse {} flags)

def main (args : List String) : IO UInt32 := do
  let cmd :: path :: flags := args | IO.eprintln "usage: vive (check | check-exe | run) FILE [flags]"; return 2
  unless cmd == "run" || ((cmd == "check" || cmd == "check-exe") && flags.isEmpty) do
    IO.eprintln "usage: vive (check | check-exe | run) FILE [flags]"; return 2
  match execute (← IO.FS.readFile path) cmd flags with
  | .error err => IO.eprintln s!"{path}: {err}"; return 1
  | .ok result => IO.println result; return 0
