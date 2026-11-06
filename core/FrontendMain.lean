import Vive.Compiler.Reference
import Vive.Compiler.Opt.Command
import Vive.Core.SSA.Print

open Vive

def main (args : List String) : IO UInt32 := do
  if let "package" :: rest := args then
    let driver := (← IO.appDir) / "../../.." / "tools/packages/build.py"
    let child ← IO.Process.spawn {cmd := "python3", args := #[driver.toString] ++ rest.toArray}
    return ← child.wait
  if let "opt" :: rest := args then return ← Compiler.Opt.run rest
  let usage := "usage: vive (check | check-exe | run | ssa) FILE [flags or procedure]\n       " ++ Compiler.LoopReport.usage ++ "\n       vive package (check|build|pack|interface|lock) MANIFEST\n       " ++ Compiler.Opt.usage
  let cmd :: path :: flags := args | IO.eprintln usage; return 2
  if cmd == "loops" then
    let root :: options := flags | IO.eprintln usage; return 2
    let some r := Compiler.LoopReport.parse {root} options | IO.eprintln usage; return 2
    return ← Compiler.LoopReport.run path r
  unless cmd == "run" || (cmd == "ssa" && flags.length == 1) || ((cmd == "check" || cmd == "check-exe") && flags.isEmpty) do
    IO.eprintln usage; return 2
  try
    let program ← Compiler.load path
    let result : Frontend.Result String := do
      match cmd with
      | "check" => pure s!"checked {program.procs.length} procedures"
      | "ssa" =>
        let p ← program.entry flags.head!
        return p.graph.format p.decl
      | "check-exe" => Compiler.checkExecutable program; return "checked executable entry and exits"
      | _ => Compiler.reference program flags
    IO.println (← IO.ofExcept result)
    return 0
  catch err => IO.eprintln (toString err); return 1
