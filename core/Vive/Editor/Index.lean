-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.LanguageFeatures
import Lean.Data.Lsp.Utf16
import Init.System.Uri
import Vive.Source.Rows
import Vive.Surface.Syntax

namespace Vive.Editor

open Lean (FileMap Json toJson)
open Lean.Lsp (Location Range Position SymbolKind)
open Surface (Site Token)

/-- Lexer sites count Unicode scalars from one. LSP positions count UTF-16
    units from zero. Keep that translation local to the document. -/
structure Document where
  path : String
  map : FileMap
  rows : Array (Array Token)
  deriving Inhabited

/-- The editor uses the compiler's streaming LF reader. Lean's FileMap
    stores the start of each line and a final byte position at EOF. -/
def Document.nextLine (row : Vive.Source.Rows.Row) : Option String.Pos :=
  if row.slice.stopPos < row.slice.str.endPos then some ⟨row.after.byte⟩ else none

def Document.fileMap (text : String) : FileMap :=
  let starts := Vive.Source.Rows.collectWith text Document.nextLine {} #[0]
  {source := text, positions := starts.push text.endPos}

def Document.parse (path text : String) : Document := Id.run do
  let map := Document.fileMap text
  let mut rows := Array.replicate map.positions.size #[]
  let tokens := Surface.lexFrame path text 1
  if let .ok ts := tokens then
    for t in ts do
      unless t.text == "<eof>" do rows := rows.modify (t.line-1) (·.push t)
  else
    -- Preserve completion on intact lines around an unfinished literal.
    for (line,i) in (text.splitOn "\n").zipIdx do
      if let .ok ts := Surface.lexFrame path line (i+1) then rows := rows.set! i ts.pop
  return {path,map,rows}

def Document.uri (d : Document) := System.Uri.pathToUri d.path
def Document.pos (d : Document) (line column : Nat) : Position :=
  d.map.leanPosToLspPos ⟨line,column-1⟩

def Document.start (d : Document) (t : Token) := d.pos t.line t.column
def Document.stop (d : Document) (t : Token) := d.pos t.line (t.column+t.text.length)
def Document.span (d : Document) (ts : Token × Token) : Range := ⟨d.start ts.1,d.stop ts.2⟩
def Document.atToken (d : Document) (t : Token) : Location := ⟨d.uri,d.span (t,t)⟩
def Document.row (d : Document) (line : Nat) := d.rows[line-1]?.getD #[]

def Document.findName (d : Document) (name : String) (line column : Nat) : Option Token :=
  (d.row line).findSome? fun t => do
    guard (t.column >= column && name.startsWith t.text)
    let at_ := d.map.lspPosToUtf8Pos (d.start t)
    guard (d.map.source.extract at_ (at_ + name) == name)
    return {t with text := name}

structure Symbol where
  name : String
  kind : SymbolKind
  location : Option Location := none
  range : Range := (location.map (·.range)).getD default
  detail : String
  typeName : String := ""
  parameters : Array String := #[]
  deriving Inhabited

def Document.symbol (d : Document) (t : Token) (kind : SymbolKind) (detail : String) : Symbol :=
  {name := t.text,kind,location := some (d.atToken t),detail}

abbrev Symbols := Std.HashMap String Symbol

structure Binding where
  symbol : Symbol
  scope : Range

structure Index where
  doc : Document
  files : Std.HashMap String String := {}
  globals : Symbols := {}
  bodies : Std.HashMap String Range := {}
  fields : Std.HashMap String Symbols := {}
  typeNames : Std.HashMap String String := {}
  locals : Array Binding := #[]
  uses : Std.HashMap Position Symbol := {}
  error : Option String := none
  deriving Inhabited

def Index.add (i : Index) (name : String) (s : Symbol) : Index :=
  {i with globals := i.globals.insert name s}

def Index.bind (i : Index) (s : Symbol) (scope : Range) : Index :=
  {i with locals := i.locals.push ⟨s,scope⟩}

def contains (r : Range) (p : Position) : Bool := r.start ≤ p && p < r.end

private def Index.scope (i : Index) (p : Position) : Symbols :=
  i.locals.foldl (fun visible b => if contains b.scope p then visible.insert b.symbol.name b.symbol else visible) i.globals

private def Index.lookup? (i : Index) (visible : Symbols) (name : String) : Option Symbol := do
  if let some s := visible[name]? then return s
  let base :: fields := name.splitOn "." | none
  let mut s ← visible[base]?
  for f in fields do s ← (← i.fields[s.typeName]?)[f]?
  return s

private def referenceChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- Include a module qualifier or place path when completing the last
    component. The returned edit replaces the qualifier as well. -/
private def Document.before (d : Document) (p : Position) : String × Position := Id.run do
  let text := d.map.source
  let stop := d.map.lspPosToUtf8Pos p
  let mut start := stop
  while start.byteIdx > 0 && referenceChar (text.get (text.prev start)) do start := text.prev start
  return (text.extract start stop,d.map.utf8PosToLspPos start)

def Index.resolve? (i : Index) (p : Position) : Option (Symbol × Range) := do
  let t ← (i.doc.row (p.line+1)).find? fun t => contains (i.doc.span (t,t)) p
  let r := i.doc.span (t,t)
  if let some s := i.uses[r.start]? then return (s,r)
  guard (Identifier.valid t.text)
  let (name,start) := i.doc.before r.end
  let s ← i.lookup? (i.scope p) name
  return (s,⟨start,r.end⟩)

private def completionKind : SymbolKind → Nat
  | .function => 3 | .module => 9 | .field => 5 | .struct => 22 | .enum => 13
  | .enumMember => 20 | .typeParameter => 25 | .constant => 21 | _ => 6

def Index.complete (i : Index) (p : Position) (previous : Option Index) : Json := Id.run do
  let (stem,start) := i.doc.before p
  let stop := ((i.doc.row (p.line+1)).find? fun t =>
    Identifier.valid t.text && contains (i.doc.span (t,t)) p).map i.doc.stop
  let r : Range := ⟨start,stop.getD p⟩
  let current := i.scope p
  -- A partial edit can stop parsing before declarations are produced.
  -- Reuse the last successful names for suggestions only.
  let previous := previous.filter fun _ => i.error.isSome
  let mut names := previous.elim current fun old => (old.scope p).insertMany current
  if let _ :: parts@(_ :: _) := (stem.splitOn ".").reverse then
    let owner := String.intercalate "." parts.reverse
    if let some s := i.lookup? names owner then
      let fields := i.fields[s.typeName]? <|> previous.bind (·.fields[s.typeName]?)
      if let some fields := fields then
        for (name,f) in fields do names := names.insert (owner ++ "." ++ name) f
  let candidates := names.toList.filter fun (n,_) => n.startsWith stem
  return toJson <| (candidates.mergeSort (fun a b => a.1 < b.1)).map fun (name,s) =>
    Json.mkObj [("label",toJson name),("detail",toJson s.detail),("kind",toJson (completionKind s.kind)),
      ("textEdit",toJson ({range := r,newText := name} : Lean.Lsp.TextEdit))]

/-- Find the innermost open call, skipping balanced argument expressions
    and optional concrete type arguments. -/
private def Index.openCall (i : Index) (p : Position) : Option (String × Nat) := do
  let mut nesting := 0
  let mut argument := 0
  let mut target := false
  for line in [:p.line+1] do
    for t in (i.doc.row (p.line+1-line)).reverse do
      if i.doc.start t ≥ p then continue
      if target then
        if t.text == ">" || t.text == ">>" then nesting := nesting + t.text.length
        else if nesting > 0 then
          if t.text == "<" then nesting := nesting - 1
        else
          guard (Identifier.valid t.text)
          return ((i.doc.before (i.doc.stop t)).1,argument)
      else
        match t.text with
        | ")" | "]" => nesting := nesting + 1
        | "(" => if nesting == 0 then target := true else nesting := nesting-1
        | "[" => nesting := nesting-1
        | "," => if nesting == 0 then argument := argument+1
        | ";" | "{" | "}" => failure
        | _ => pure ()
  failure

def Index.signatureHelp (i : Index) (p : Position) (previous : Option Index) : Option Json := do
  let (name,active) ← i.openCall p
  let s ← i.globals[name]? <|> previous.bind (·.globals[name]?)
  guard (s.kind == .function)
  let params := s.parameters.map fun item => Json.mkObj [("label",toJson item)]
  let sig := Json.mkObj [("label",toJson s.detail),("parameters",toJson params)]
  return Json.mkObj [("signatures",toJson #[sig]),("activeSignature",toJson 0),
    ("activeParameter",toJson (min active (params.size-1)))]

def Index.outline (i : Index) : Json :=
  let own := i.globals.toList.filterMap fun (name,s) =>
    if s.name == name && s.location.any (·.uri == i.doc.uri) then some s else none
  toJson <| (own.mergeSort (fun a b => a.range.start < b.range.start)).map fun s =>
    Lean.Lsp.DocumentSymbol.mk {
      name := s.name,detail? := some s.detail,kind := s.kind
      range := s.range,selectionRange := s.location.get!.range}

end Vive.Editor
