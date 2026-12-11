-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Source
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Compiler.Correspondence.Framed.Phrases

/-! Read a single-result logical frame as a word expression. -/
namespace Vive.Compiler.Correspondence
open Core

private def word := Surface.Ty.named "(unsigned word)"
private def surfaceType : Ty → Option Surface.Ty
  | .word => some word | .bytes => some (.view .bytes)
  | .mutbytes => some (.view .mutableBytes) | _ => none

/-- Read straight-line logical assignments and returns in the framed
    place scope. Each assignment introduces its place for subsequent
    expressions, including names reserved in the brace grammar. -/
private def expressionRows (places : List String) (tokens : Array Surface.Token) :
    Option (Array Surface.Stmt) := do
  let mut ctx : Framed.SyntaxContext := {path := "<frame>", logical := true, places := .ofList places}
  let mut body := #[]
  for row in ← Framed.block tokens do
    let .statement words _ := row | none
    match ← (Framed.Statement.parse ctx words).toOption with
    | .assign token fresh e =>
      let stmt := if fresh || !ctx.places.contains token.text then Surface.Stmt.bind token none e
        else .assign token e
      body := body.push stmt
      ctx := {ctx with places := ctx.places.insert token.text}
    | .returnValues true [e] =>
      let head ← words.head?
      body := body.push (.ret head.val.toSite (some e))
    | _ => none
  return body

/-- Interpret word-valued logical returns with the arithmetic mode at the
    defining site, including a local override of the enclosing file. -/
def Frame.Source.expression (s : Frame.Source) (input : Checked) : Result Expression.Source := do
  if s.enclosing.isSome then throw "lifted commands must be read in their enclosing scope"
  let some logical := s.body.logical | throw "requires a logical expression"
  let ps ← s.ports
  let some result := ps.getLast? | throw "requires one word result"
  unless result.ty == Ty.word && !result.entry && result.yes && !result.no &&
        logical.success == [result.name] && logical.failure.isEmpty do throw "requires one fresh success word"
  let params ← ps.dropLast.mapM fun a => do
    let some ty := surfaceType a.ty | throw "unsupported framed input"
    unless a.entry && a.yes && a.no && a.roots.isNone do throw "requires retained inputs"
    pure (a.name,ty)
  let parser := do
    let stmts ← Surface.block
    Surface.expect "<eof>"
    pure stmts
  let stmts ← match Surface.Pass.finish parser {path := "<frame>", tokens := s.body.tokens} with
    | .ok (stmts, _) => pure stmts
    | .error err =>
      let some body := expressionRows (ps.map (·.name)) s.body.tokens | throw err
      pure body
  let f : Surface.CheckedFunction := {
    path := "", params := params.toArray, result := word
    decl := {name := default,isPublic := true,value := .function {body := .statements stmts}}}
  let mut types : Surface.TypeEnv := {domains := Std.HashMap.ofList [(word.spelling,.interval 0 (2^64-1))]}
  let mut names := {}
  for token in s.body.tokens do
    let some target := s.resolve token.text | continue
    let some q := input.findProc? target | continue
    let some out := q.decl.args.getLast? | continue
    if out.ty != Ty.word || out.live then continue
    let args := q.decl.args.dropLast
    let some params := args.mapM (fun a => (surfaceType a.ty).map (a.name,·)) | continue
    types := {types with signatures := types.signatures.insert token.text {result := word,params := params.toArray}}
    names := names.insert token.text target
  return {types,fn := f,names,frame? := some s.signature,wrapping := logical.arithmetic.word == .wrapping}

end Vive.Compiler.Correspondence
