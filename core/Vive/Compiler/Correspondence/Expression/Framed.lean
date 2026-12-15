-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Expression.Source
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Compiler.Correspondence.Selection.Instances

/-! Read a single-result logical frame as a word expression. -/
namespace Vive.Compiler.Correspondence
open Core

private def accepts : Ty → Bool
  | .word | .bytes | .mutbytes => true
  | _ => false

private def expressionRows (places : List String) (frame : Surface.Frame.Body) :
    Result (List Framed.Statement) := do
  let mut ctx : Framed.SyntaxContext := {path := "<frame>", exits := frame.logical, places := .ofList places}
  let mut body := []
  let some rows := Framed.block frame.tokens | throw "expected a straight-line body"
  for row in rows do
    let .statement words _ := row | throw "expected a straight-line statement"
    let stmt ← Framed.Statement.parse ctx words
    if let .assign token _ _ := stmt then
      ctx := {ctx with places := ctx.places.insert token.text}
    body := stmt :: body
  return body.reverse

/-- Interpret word-valued logical returns with the arithmetic mode at the
    defining site, including a local override of the enclosing file. -/
def Frame.Source.expression (s : Frame.Source) (input : Checked) (named : Selection.Names) :
    Result Expression.Source := do
  if s.enclosing.isSome then throw "lifted commands must be read in their enclosing scope"
  let logical := s.body.logical
  let ps ← s.ports
  let some result := ps.getLast? | throw "requires one word result"
  unless result.ty == Ty.word && !result.entry && result.yes && !result.no &&
        logical.success == [result.name] && logical.failure.isEmpty do throw "requires one fresh success word"
  let params ← ps.dropLast.mapM fun a => do
    unless accepts a.ty do throw "unsupported expression input"
    unless a.entry && a.yes && a.no && a.roots.isNone do throw "requires retained inputs"
    let place : Link.Place := ⟨a.ty,true,true,true,a.value,none,none,none⟩
    pure (a.name,place)
  let body ← expressionRows (ps.map (·.name)) s.body
  let callee? := fun (t : Surface.Token) => do
    guard (!t.isIntrinsic && !t.isConstructor && !t.isReceiver)
    let calls := s.environment.calls
    let authored ← (calls.definitionTarget? logical.qualifier t).toOption
    let target ← s.resolve (authored.getD (calls.resolveTarget logical.qualifier t.text).1)
    let symbol ← Selection.symbolOf named ⟨target,[]⟩
    let q ← input.findProc? target
    let out ← q.decl.args.getLast?
    guard (out.ty == Ty.word && !out.live)
    let args := q.decl.args.dropLast.map (·.ty)
    guard (args.all accepts)
    return (symbol,args)
  return {params := params.toArray,body,callee?,wrapping := logical.arithmetic.word == .wrapping}

end Vive.Compiler.Correspondence
