-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Syntax.Tree

namespace Vive.Surface

/-- A package contract can declare exits/effects without an implementation. A definition
    unit can fill those declarations with `implements`. All bodies use the same grammar. -/
inductive ModuleRole where
  | source | interface | implementation
  deriving BEq

inductive ParamMode where
  | value | view | edit | take
  deriving Inhabited, Repr, BEq

def ParamMode.spelling : ParamMode → String
  | .value => "value" | .view => "view" | .edit => "edit" | .take => "take"

structure ParamDecl where
  name : Token
  mode : ParamMode := .value
  type : Option TypeRef := none
  origin : Option Token := none
  deriving Inhabited, Repr

/-- Omission can infer a value or retained view, never a mode or a transfer. -/
def ParamDecl.permitsInferredReturn (p : ParamDecl) : Bool :=
  p.mode == .value || p.mode == .view || p.type.isSome

structure ExitDecl where
  edge : Token
  live : Array Token
  tag : Token
  payload : Array Token
  deriving Inhabited, Repr

inductive FunctionBody where
  | statements (stmts : Array Stmt)
  | framed (procedure : Source.Procedure) (lines : Array Source.Line)
  | signature
  | provider (target : Token) (args : Array Token)
  | forwarding (target : Token) (bindings : Array (Token × Expr))
  /-- Includes the declaration name and final brace. The operation grammar owns
      its role bindings and continuations, which require the checked provider. -/
  | operation (tokens : Array Token)
  deriving Inhabited, Repr

structure FunctionDecl where
  /-- Reserved numeric template header; executable admission requires instance elaboration. -/
  typeParameters : Array Token := #[]
  params : Array ParamDecl := #[]
  result : Option TypeRef := none
  effects : Option (Array Token) := none
  exits : Array ExitDecl := #[]
  body : FunctionBody := .signature
  bodySpan : Option (Token × Token) := none
  /-- The original explicit bound of a body paired with a separate callable declaration. -/
  implementationEffects : Option (Array Token) := none
  deriving Inhabited, Repr

inductive DeclValue where
  | domain (low high : Int)
  | record (fields : Array (Token × TypeRef))
  | sum (variants : Array (Token × Array TypeRef))
  | resource (finalizer : Option Token)
  | function (fn : FunctionDecl)
  | implements (params : Array Token) (body : Array Stmt)
  | projection (members : Array Token) (result : TypeRef)
  deriving Inhabited, Repr

structure Decl where
  name : Token
  isPublic : Bool
  value : DeclValue
  /-- Inclusive range from the visibility modifier or declaration keyword/name to the last
      delimiter, in the original file. Useful for authoring tools editing a complete unit. -/
  span : Token × Token := default
  /-- Ordinary definitions and `implements` retain the delimiters of the editable body. -/
  bodySpan : Option (Token × Token) := none
  deriving Inhabited, Repr

structure ImportDecl where
  path : Token
  alias : Token
  deriving Inhabited, Repr

structure ParsedModule where
  name : Token
  imports : Array ImportDecl
  declarations : Array Decl
  statementHeads : StatementHeads := {}
  /-- Value calls for which a mixed unit may need a physical contract. -/
  calledValues : List String := []
  deriving Inhabited, Repr

end Vive.Surface
