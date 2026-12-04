-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.WindowSyntax

/-! A lookup that consumes a materialized receiver. A nested
    subscript can use a snapshot of its enclosing expression. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Cells

inductive Kind where
  | resident
  | descriptor
  | view
  deriving DecidableEq

structure Query where
  owner : Surface.Expr
  site : Surface.Site
  coordinate : Windows.Coordinate
  kind : Kind
  first : String
  input : String
  output : String
  snapshot : Bool
  published : String

def Query.expr (q : Query) := Surface.Expr.index q.owner q.site q.coordinate.expr

end Vive.Compiler.Correspondence.Framed.Indexed.Cells
