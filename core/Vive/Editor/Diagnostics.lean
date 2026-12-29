-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Index
import Vive.Surface.Driver.Wire
import Vive.Core.DebugInfo
import Vive.Surface.Frame.LocatedMessage

namespace Vive.Editor
open Lean (Json toJson)
open Lean.Lsp (Range)

structure Problem where
  file : String := ""
  line : Nat := 0
  column : Option Nat := none
  code : Option String := none
  message : String
  related : List Surface.CoreRejection.Related := []

def Problem.details (file : String) (line : Nat) (column : Option Nat) (j : Json) (reason : String) : Problem :=
  {file,line,column,code := Surface.Driver.string? j "code"
   message := (Surface.Driver.string? j "message").getD reason
   related := (j.getObjValAs? (List Surface.CoreRejection.Related) "related").toOption.getD []}

open Surface.Frame in
def Problem.atAddress (file : String) (line : Nat) (address : LocatedMessage.Address) (reason : String) : Problem :=
  let column := match address with | .row => none | .token c => some c
  match Surface.CoreRejection.typed? reason with
  | some (kind,text) => Problem.details file line column (Json.mkObj (Surface.CoreRejection.fields kind text)) reason
  | none => {file,line,column,code := if column.isNone then some "S_CORE_REJECTED" else none,message := reason}

/-- Decode the machine envelope before looking for an unqualified source
    address. A checked row alone gives no evidence about the column. -/
def Problem.read (error : String) : Problem := Id.run do
  if let some j := Surface.CoreRejection.read? error <|> Surface.Driver.diagnostic? error then
    return Problem.details ((Surface.Driver.string? j "source").getD "")
      ((j.getObjValAs? Nat "line").toOption.getD 0) (j.getObjValAs? Nat "column").toOption j error
  if (Surface.CoreRejection.typed? error).isSome then return Problem.atAddress "" 0 .row error
  let mut path := ""
  let parts := error.splitOn ": "
  for (part,i) in parts.zipIdx do
    path := if path.isEmpty then part else path ++ ": " ++ part
    let message := String.intercalate ": " (parts.drop (i+1))
    if let some (file,line) := Core.sourceLine? path then return Problem.atAddress file line .row message
    if part.startsWith "line " then
      if let some line := (part.drop 5).toNat? then
        return Problem.atAddress (String.intercalate ": " (parts.take i)) line .row message
  return {message := error}

def Problem.inFiles (files : List String) (error : String) : Problem :=
  match Surface.Frame.LocatedMessage.inFiles files error with
  | some msg => Problem.atAddress msg.file msg.line msg.address msg.reason
  | none => Problem.read error

def Index.paths (i : Index) := i.doc.path :: (i.files.keys ++ i.files.values)

def Index.pathFor (i : Index) (p : Problem) : String :=
  if p.file.isEmpty || p.file == i.doc.path then i.doc.path else
    i.files.getD p.file (((_root_.System.FilePath.mk i.doc.path).parent.getD ".") / p.file).toString

/-- LSP requires a range even for a row. Use the authored line, not
    the first token. The EOF sentinel follows the last unterminated row. -/
def Document.rowRange (d : Document) (line : Nat) : Range :=
  let start := d.map.origin (line-1)
  let stop := d.map.origin line
  let newline := if line + 1 >= d.map.positions.size then 0
    else if stop.byte >= start.byte + 2 && d.map.source.toUTF8[stop.byte-2]? == some 13 then 2 else 1
  ⟨⟨line-1,0⟩,⟨line-1,stop.utf16 - start.utf16 - newline⟩⟩

def Problem.range (p : Problem) (doc : Document) : Range :=
  match p.column with
  | none => doc.rowRange p.line
  | some column =>
    let pos := doc.pos p.line column
    let t := (doc.row p.line).find? fun t => t.column + t.text.length > column
    (t.map fun t => doc.span (t,t)).getD ⟨pos,pos⟩

def Problem.context (p : Problem) (links : List Json) : List (String × Json) :=
  if p.code == some Core.IR.FrameOrigin.code then
    [("data",Json.mkObj (Surface.CoreRejection.frameContext p.related)),
     ("relatedInformation",toJson links)]
  else []

def Problem.report (p : Problem) (doc : Document) (links : List Json := []) : Json :=
  Json.mkObj <| [("range",toJson (p.range doc)),("severity",toJson 1),("source","vive"),("message",toJson p.message)] ++
    (p.code.toList.map fun c => ("code",toJson c)) ++ p.context links

end Vive.Editor
