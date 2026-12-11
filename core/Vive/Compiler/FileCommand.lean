-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect
import Vive.Compiler.LoopReport
import Vive.Compiler.Reference
import Vive.Core.SSA.Print

namespace Vive.Compiler.FileCommand

def usage (extra : List String := []) : IO UInt32 := do
  IO.eprintln <| "usage: " ++ String.intercalate "\n       "
    (["vive (check | check-exe | run | ssa) FILE [flags or procedure]",
      Inspect.usage, LoopReport.usage] ++ extra)
  return 2

private def process (path : String) (query : Core.Checked → Frontend.Result String) : IO UInt32 := do
  try
    IO.println (← IO.ofExcept (query (← load path)))
    return 0
  catch err => IO.eprintln (toString err); return 1

/-- Core file commands shared by the checkout and the installed compiler. -/
def run (other : List String → IO UInt32) : List String → IO UInt32
  | "inspect" :: args => Inspect.command args
  | "loops" :: args => LoopReport.command args
  | ["check", path] => process path fun p => pure s!"checked {p.procs.length} procedures"
  | ["check-exe", path] => process path fun p => do
    checkExecutable p
    return "checked executable entry and exits"
  | ["ssa", path, name] => process path fun p => do
    let proc ← p.entry name
    return proc.graph.format proc.decl
  | "run" :: path :: flags => process path fun p => reference p flags
  | "check" :: _ | "check-exe" :: _ | "ssa" :: _ | ["run"] => usage []
  | args => other args

end Vive.Compiler.FileCommand
