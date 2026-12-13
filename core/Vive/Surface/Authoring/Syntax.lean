-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.SyntaxJson
import Vive.Surface.Authoring.Definition
import Vive.Source.Imports
import Vive.Surface.Lexer

namespace Vive.Surface.Authoring
open Lean

open SyntaxJson (token span)

def definitions (path source : String) : Except String (Std.HashMap (Nat × Nat) (Token × Bool × (Token × Token))) := do
  let doc := Document.ofString source
  let mut rows := Array.replicate doc.starts.size #[]
  for t in ← lex path source 1 do
    unless t.text == "<eof>" do rows := rows.modify (t.line-1) (·.push t)
  return doc.bodies rows

/-- Locate handwritten bodies without requiring unrelated declarations to type check. -/
def outline (path source : String) : Except String Json := do
  let source ← Source.Comments.read path source
  let header ← Source.ImportHeader.read path source
  let bodies ← definitions path source
  let functions := bodies.toList.mergeSort (fun x y => x.1.1 < y.1.1)
  return Json.mkObj [
    ("module", toJson (header.owner?.getD ((_root_.System.FilePath.mk path).fileStem.getD path))),
    ("imports", toJson (header.items.map (·.name))),
    ("functions", toJson (functions.map fun (_,name,pub,body) =>
      Json.mkObj [("name",token name),("public",toJson pub),("body",span body)]))]

/-- A replacement can start with an inline marker or indented statements.
    Admission of the resulting file checks its syntax, types and obligations. -/
def fragment (path source : String) : Except String Unit := do
  let tokens ← lex path source 1
  for t in tokens do
    if t.text == "<eof>" then break
    if t.column == 1 && !(t.line == 1 && t.text == "=>") then
      failAt path t.toSite "S_SYNTAX" "indent the replacement body or start an inline body with '=>'"

end Vive.Surface.Authoring
