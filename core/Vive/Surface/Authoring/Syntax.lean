-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.SyntaxJson

namespace Vive.Surface.Authoring
open Lean

open SyntaxJson (token span)

private def functionDecl (decl : Decl) : Option Json := Id.run do
  let fn ← match decl.value with
    | .function f => pure f
    | .implements .. => pure ({ bodySpan := decl.bodySpan } : FunctionDecl)
    | _ => return none
  return some <| Json.mkObj [("name",token decl.name), ("public",toJson decl.isPublic),
    ("declaration",span decl.span), ("body",(fn.bodySpan.map span).getD Json.null)]

/-- The parsed source outline is available even when type checking subsequently refuses. -/
def outline (m : ParsedModule) : Json := Json.mkObj [
  ("module", toJson m.name.text),
  ("imports", Json.arr <| m.imports.map fun i => Json.arr #[token i.path, token i.alias]),
  ("functions", Json.arr <| m.declarations.filterMap functionDecl)]

/-- An editor replacement must be exactly one syntactically complete body. -/
def fragment (path source : String) : Except String Unit := do
  let p : Parse Unit := do discard block; expect "<eof>"
  discard <| Pass.finish p {path, tokens := ← lex path source 1 true, moduleLimits := true}

end Vive.Surface.Authoring
