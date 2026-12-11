-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.SyntaxJson

namespace Vive.Surface.Authoring
open Lean

open SyntaxJson (token span)

def functionDecl (decl : Decl) : Option Json := Id.run do
  let fn ← match decl.value with
    | .function f => pure f
    | .implements .. => pure ({ bodySpan := decl.bodySpan } : FunctionDecl)
    | _ => return none
  return some <| Json.mkObj [("name",token decl.name), ("public",toJson decl.isPublic),
    ("declaration",span decl.span), ("body",(fn.bodySpan.map span).getD Json.null)]

def importsJson (m : ParsedModule) : Json :=
  .arr <| m.imports.map fun i => Json.arr #[token i.path, token i.alias]

/-- The parsed source outline is available even when type checking subsequently refuses. -/
def outline (m : ParsedModule) : Json := Json.mkObj [
  ("module", toJson m.name.text),
  ("imports", importsJson m),
  ("functions", Json.arr <| m.declarations.filterMap functionDecl)]

/-- Parse one complete value body and report whether its last lexical span is
    a line comment that would continue into a same-line suffix. -/
def fragmentBoundary (path source : String) : Except String Bool := do
  let finish := fun last tokens => (tokens,Lexer.lineComment source false last (Lexer.byteAt source last))
  let (tokens,comment) ← Lexer.scanWith source path false finish 0 1 1 #[]
  let p : Parse Unit := do discard Parser.valueBody; expect "<eof>"
  discard <| Pass.finish p {path, tokens, recordHeads := true}
  return comment

/-- An editor replacement must be exactly one syntactically complete body. -/
def fragment (path source : String) : Except String Unit := do
  discard <| fragmentBoundary path source

end Vive.Surface.Authoring
