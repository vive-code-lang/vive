-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Diagnostic
import Vive.Source.Module

namespace Vive.Compiler

def checkFiles (files : Source.Files) (configure : Core.Program → Frontend.Result Core.Program := pure) : IO Core.Checked :=
  IO.ofExcept ((fromFiles files configure).mapError (Diagnostic.file files))

/-- Host bindings may grant layouts before admission. -/
def load (file : System.FilePath) (configure : Core.Program → Frontend.Result Core.Program := pure)
    (choices : Source.Implementations := {}) : IO Core.Checked := do
  checkFiles (← Source.load file (choices := choices)) configure

end Vive.Compiler
