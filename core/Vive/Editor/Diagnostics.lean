-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.Driver.Wire
import Vive.Core.DebugInfo
import Vive.Surface.Frame.Origins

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

open Surface.Frame in
def Problem.atAddress (file : String) (line : Nat) (address : LocatedMessage.Address) (reason : String) : Problem :=
  match address with
  | .declaration | .row => {file,line,message := reason}
  | .token column =>
    -- Decode the Surface code and optional details independently of
    -- the file name, which can itself contain diagnostic separators.
    match Surface.Driver.diagnostic? (LocatedMessage.render none line address reason) with
    | some j => {file,line,column,code := Surface.Driver.string? j "code",
                 message := (Surface.Driver.string? j "message").getD reason}
    | none => {file,line,column,message := reason}

def Problem.forFile (error file : String) : Option Problem := do
  guard (error.startsWith file)
  let (line,address,reason) ← Surface.Frame.LocatedMessage.read (some file) error
  return Problem.atAddress file line address reason

def Problem.prefer (error : String) (best : Option Problem) (file : String) : Option Problem :=
  if best.any (fun p => p.file.length >= file.length) then best
  else Problem.forFile error file <|> best

/-- Prefer the longest known document whose name is followed by a valid
    address. A colon, space or decimal field can be part of the name. -/
def Problem.inFiles (files : List String) (error : String) : Problem :=
  match files.foldl (Problem.prefer error) none with
  | some p => p
  | none => Problem.read error

def Index.paths (i : Index) := i.doc.path :: (i.files.keys ++ i.files.values)

def Index.pathFor (i : Index) (p : Problem) : String :=
  if p.file.isEmpty || p.file == i.doc.path then i.doc.path else
    i.files.getD p.file (((_root_.System.FilePath.mk i.doc.path).parent.getD ".") / p.file).toString

def Problem.report (p : Problem) (doc : Document) : Json :=
  let pos := doc.pos p.line p.column
  let t := (doc.row p.line).find? fun t => t.column + t.text.length > p.column
  let range := (t.map fun t => doc.span (t,t)).getD (⟨pos,pos⟩ : Range)
  Json.mkObj <| [("range",toJson range),("severity",toJson 1),("source","vive"),("message",toJson p.message)] ++
    p.code.toList.map fun c => ("code",toJson c)

end Vive.Editor
