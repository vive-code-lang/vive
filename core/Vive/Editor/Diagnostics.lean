-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.Driver.Wire
import Vive.Core.DebugInfo

namespace Vive.Editor
open Lean (Json toJson)
open Lean.Lsp (Range)

structure Problem where
  file : String := ""
  line : Nat := 1
  column : Nat := 1
  code : Option String := none
  message : String

/-- Surface reports a code and a token. Core reports a checked instruction's
    file and line. Keep either frontend's explanation intact. -/
def Problem.read (error : String) : Problem := Id.run do
  if let some j := Surface.Driver.diagnostic? error then
    return {
      file := (Surface.Driver.string? j "source").getD ""
      line := (j.getObjValAs? Nat "line").toOption.getD 1
      column := (j.getObjValAs? Nat "column").toOption.getD 1
      code := Surface.Driver.string? j "code"
      message := (Surface.Driver.string? j "message").getD error }
  let mut path := ""
  let parts := error.splitOn ": "
  for (part,i) in parts.zipIdx do
    path := if path.isEmpty then part else path ++ ": " ++ part
    let message := String.intercalate ": " (parts.drop (i+1))
    if let some (file,line) := Core.sourceLine? path then return {file,line,message}
    if part.startsWith "line " then
      if let some line := (part.drop 5).toNat? then
        return {file := String.intercalate ": " (parts.take i),line,message}
  return {message := error}

def Problem.report (p : Problem) (doc : Document) : Json :=
  let pos := doc.pos p.line p.column
  let t := (doc.row p.line).find? fun t => t.column + t.text.length > p.column
  let range := (t.map fun t => doc.span (t,t)).getD (⟨pos,pos⟩ : Range)
  Json.mkObj <| [("range",toJson range),("severity",toJson 1),("source","vive"),("message",toJson p.message)] ++
    p.code.toList.map fun c => ("code",toJson c)

end Vive.Editor
