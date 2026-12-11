-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import ViveProofs.Parser.DefinitionBody

/-! A declaration refers to its block, value definition, scalar binding
and framed procedure sublanguages. The same enclosing rules can be interpreted
with the production readers or with their independent syntax trees. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor Expr DeclValue block)
open Vive.Surface.Parser (framedFunction scalarExpr)

structure BodyRules where
  block : BlockRule
  definition : BlockRule
  scalar : ReadRule Expr
  frame : String → ReadRule (Token × DeclValue)

def ScalarRead (s : Cursor) (e : Expr) (t : Cursor) := ReadExpr 1 s e t ∧ scalarExpr e

def parserBodies : BodyRules := ⟨Reads block,Reads Vive.Surface.Parser.valueBody,ScalarRead,fun path => Reads (framedFunction path)⟩

end ViveProofs.Parser.Declarations
