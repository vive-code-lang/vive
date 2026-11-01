-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Scheduler
import Vive.Frontend

namespace Vive.Compiler

structure Program where
  graph : Values.Checked

def check (modules : List Source.Module) : Frontend.Result Program :=
  Program.mk <$> (Vive.Frontend.program modules >>= Values.check)

def load (file : System.FilePath) : IO Program := do
  IO.ofExcept ((← Source.load file).modules >>= check)

def Program.entry (p : Program) (name : String) : Frontend.Result Values.CheckedProc :=
  (p.graph.findProc? name).elim (.error (if name == "main" then "expected a main procedure" else s!"unknown procedure '{name}'")) pure

def Program.reachable (p : Program) : String → Frontend.Result Values.Checked :=
  Values.withCheckedLowering p.graph (fun _ lower => lower)

def Program.bankEntry? (p : Program) (name : String) : Frontend.Result (Option LowLevel.Checked) :=
  Scheduler.certify <$> p.reachable name

/-- A closed service exposes its rows and protocol receipt. A scalar main
    supplies the ordinary one-word result ABI. Both use the same declarations. -/
def Program.serviceMain (p : Program) : Bool :=
  (p.graph.findProc? "main").any fun q => q.decl.capabilities.used || !q.decl.wordEntryResult.isOk

def Program.description (p : Program) := s!"checked {p.graph.procs.length} procedures"

end Vive.Compiler
