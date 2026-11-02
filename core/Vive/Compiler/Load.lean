-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower
import Vive.Frontend

namespace Vive.Compiler

def check (modules : List Source.Module) : Frontend.Result Core.Checked := do
  Core.check (← Frontend.declarations modules).program

/-- In-memory clients resolve and check the same declarations as the file loader. -/
def fromSource (text : String) : Frontend.Result Core.Checked := do
  check [← Source.parse text]

/-- Host bindings may grant layouts before admission. Every executable and
    export starts from the resulting checked graph. -/
def load (file : System.FilePath) (configure : Core.Program → Frontend.Result Core.Program := pure) : IO Core.Checked := do
  let source ← Frontend.load file
  IO.ofExcept (configure source.program >>= Core.check)

def _root_.Vive.Core.Checked.entry (p : Core.Checked) (name : String) : Frontend.Result Core.CheckedProc :=
  (p.findProc? name).elim (.error (if name == "main" then "expected a main procedure" else s!"unknown procedure '{name}'")) pure

def _root_.Vive.Core.Checked.reachable (p : Core.Checked) : String → Frontend.Result Core.Checked :=
  Core.withCheckedLowering p (fun _ lower => lower)

/-- A closed service exposes its rows and protocol receipt. A scalar main
    supplies the ordinary one-word result ABI. Both use the same declarations. -/
def _root_.Vive.Core.Checked.serviceMain (p : Core.Checked) : Bool :=
  (p.findProc? "main").any fun q => q.decl.capabilities.used || !q.decl.wordEntryResult.isOk

def _root_.Vive.Core.Checked.description (p : Core.Checked) := s!"checked {p.procs.length} procedures"

end Vive.Compiler
