-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lanes
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Correspondence.Selection.Instances

namespace Vive.Compiler.Correspondence.Expression
open Core

/-- A straight-line body in its declaration's arithmetic and call scope. -/
structure Source where
  params : Array (String × Link.Place)
  body : List Framed.Statement
  names : Std.HashMap String (String × List Ty)
  wrapping : Bool

def Source.packed? (c : Source) (token : Surface.Token) : Option IR.LaneOp :=
  if c.names.contains token.text then none else Surface.Lanes.parse? token

def Source.concrete (c : Source) (named : Selection.Names) : Source :=
  if named.isEmpty then c else
    let names := c.names.fold (fun m key (n,types) =>
      match Selection.symbolOf named ⟨n,[]⟩ with
      | some symbol => m.insert key (symbol,types)
      | none => m) {}
    {c with names}

end Vive.Compiler.Correspondence.Expression
