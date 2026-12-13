-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Link.Frame

namespace Vive.Compiler.Correspondence.Expression
open Core

/-- A straight-line body in its declaration's arithmetic and call scope. -/
structure Source where
  params : Array (String × Link.Place)
  body : List Framed.Statement
  callee? : Surface.Token → Option (String × List Ty)
  wrapping : Bool

end Vive.Compiler.Correspondence.Expression
