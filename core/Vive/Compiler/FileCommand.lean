-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.CommandSource
import Vive.Compiler.Coverage.Command
import Vive.Compiler.Inspect
import Vive.Compiler.LoopReport
import Vive.Compiler.Opt.Command
import Vive.Compiler.Reference
import Vive.Core.SSA.Print

namespace Vive.Compiler.FileCommand

def usage (extra : List String := []) : IO UInt32 := do
  IO.eprintln <| "usage: " ++ String.intercalate "\n       "
    (["vive (check | check-exe | run | ssa) FILE [flags or procedure]",
      Inspect.usage, LoopReport.usage] ++ extra)
  return 2

/-- Core file commands shared by the checkout and the installed compiler. -/
def run (other : List String → IO UInt32) : List String → IO UInt32
  | "inspect" :: args => Inspect.command args
  | "loops" :: args => LoopReport.command args
  | "opt" :: args => Opt.run args
  | "coverage" :: path :: flags => Coverage.launch (path :: flags)
  | ["coverage"] => usage [Coverage.usage]
  | ["check", path] => CommandSource.query path fun p _ => pure s!"checked {p.procs.length} procedures"
  | ["check-exe", path] => CommandSource.query path fun p input => do
    checkExecutable p (← input.resolve p "main")
    return "checked executable entry and exits"
  | ["ssa", path, name] => CommandSource.query path fun p input => do
    let proc ← p.entry (← Entries.inspectFile p input.files input.files.texts.head!.1 name)
    return proc.graph.format proc.decl
  | "run" :: path :: flags => CommandSource.query path fun p input => reference p flags (input.resolve p) input.typeLabel
  | "check" :: _ | "check-exe" :: _ | "ssa" :: _ | ["run"] => usage []
  | args => other args

end Vive.Compiler.FileCommand
