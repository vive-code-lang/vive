-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Source
import Vive.Surface.Body

/-! The same observed lowering supplies generated value workers and
    location hints for the independent lexical validator. -/
namespace Vive.Compiler.Correspondence.Values
open Core

def lower (c : Expression.Source) : Result (Surface.ProcedureLayout × Surface.CompiledBody) := do
  let some layout := c.layouts[c.fn.decl.name.text]? | throw "missing value signature"
  let body ← Surface.compileBody c.fn.path c.types c.fn layout c.layouts c.providers none c.operands (observe := true)
  return (layout,body)

end Vive.Compiler.Correspondence.Values
