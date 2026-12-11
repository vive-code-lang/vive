-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Source.Module

namespace Vive.Compiler

/-- Host bindings may grant layouts before admission. -/
def load (file : System.FilePath) (configure : Core.Program → Frontend.Result Core.Program := pure)
    (choices : Source.Implementations := {}) : IO Core.Checked := do
  IO.ofExcept (fromFiles (← Source.load file (choices := choices)) configure)

end Vive.Compiler
