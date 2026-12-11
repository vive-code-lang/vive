-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Source.Call
import Vive.Source.LineLexer
import Vive.Source.Procedure
import Vive.Surface.Operations.Frame

namespace Vive.Compiler.Correspondence.Frame
open Core

/-- A provider operation unit carries the authored site of each labelled
    command. Preserve those sites from the header through both exits. -/
def operation (u : Surface.Operations.Unit) (path : String) : Result Vive.Source.Declaration := do
  let lines := u.lines.map fun l =>
    ({file := some path,number := l.origin.line,column := l.origin.column
      content := .ofWords (Vive.Source.lineTokens l.text.toSubstring)} : Vive.Source.Line)
  let d : Vive.Source.Declaration := {
    header := lines[0]!,body := lines.extract 1 (lines.size - 1),sourceName? := some u.name.text}
  return {d with procedure := some (← d.parseProcedure)}

end Vive.Compiler.Correspondence.Frame
