-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.LanguageFeatures
import Init.System.Uri
import Vive.Editor.Changes
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.CallScope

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
    let at_ := Document.offset d.map (d.start t)
    guard (d.map.source.extract at_ (at_ + name) == name)
    return {t with text := name}

/-- Find the consecutive parts of a frame word. The reader joins
    their spellings across whitespace, comments and quoted parts.
    The returned endpoints retain the full authored interval. -/
def Document.nameSpan? (d : Document) (name : String) (row index : Nat) : Option (Token × Token) :=
  if row < d.rows.size then
    if h : index < (d.row (row+1)).size then
      let t := (d.row (row+1))[index]
      let part := Surface.Frame.symbolText t
      if name == part then some (t,t)
      else if name.startsWith part then
        (d.nameSpan? (name.drop part.length) row (index+1)).map (fun rest => (t,rest.2))
      else none
    else d.nameSpan? name (row+1) 0
  else none
termination_by (d.rows.size-row, (d.row (row+1)).size-index)

/-- The diagnostic header starts at the keyword. Definition links
    select the spelling immediately after it, even for "proc proc". -/
def Document.afterProc? (d : Document) (name : String) (line column : Nat) : Option (Token × Token) := do
  let row := d.row line
  let i ← row.findIdx? fun t => t.column >= column && t.text != "pub" && t.text != "private"
  let keyword ← row[i]?
  guard (keyword.text == "proc")
  d.nameSpan? name (line-1) (i+1)

def Document.findProcedure (d : Document) (name : String) (line column : Nat) : Option (Token × Token) :=
  d.afterProc? name line column <|> (d.findName name line column).map fun t => (t,t)

def Document.atSpan (d : Document) (ts : Token × Token) : Location := ⟨d.uri,d.span ts⟩

structure Symbol where
  name : String
  kind : SymbolKind
  location : Option Location := none
  range : Range := (location.map (·.range)).getD default
  detail : String
  typeName : String := ""
  parameters : Array String := #[]
  deriving Inhabited

def Document.symbolAt (d : Document) (name : String) (ts : Token × Token) (kind : SymbolKind) (detail : String) : Symbol :=
  {name,kind,location := some (d.atSpan ts),detail}

def Document.symbol (d : Document) (t : Token) (kind : SymbolKind) (detail : String) : Symbol :=
  d.symbolAt t.text (t,t) kind detail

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
  calls : Surface.Frame.Callables := {}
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

def Index.scope (i : Index) (p : Position) : Symbols :=
  i.locals.foldl (fun visible b => if contains b.scope p then visible.insert b.symbol.name b.symbol else visible) i.globals

def Index.lookup? (i : Index) (visible : Symbols) (name : String) : Option Symbol := do
  if let some s := visible[name]? then return s
  let base :: fields := name.splitOn "." | none
  let mut s ← visible[base]?
  for f in fields do s ← (← i.fields[s.typeName]?)[f]?
  return s

def referenceChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- Include a module qualifier or place path when completing the last
    component. The returned edit replaces the qualifier as well. -/
def Document.before (d : Document) (p : Position) : String × Position :=
  let prefix_ : Substring := ⟨d.map.source,0,Document.offset d.map p⟩
  let name := prefix_.takeRightWhile referenceChar
  (name.toString,d.map.utf8PosToLspPos name.startPos)

def recordName : Core.Ty → String
  | .ref t => recordName t
  | .packedBytes _ (.packet id) => id.val
  | .mutbytes => "bytes"
  | .named n _ => n
  | t => t.spelling

/-- Find the beginning of a same-line receiver. The Surface reader decides
    whether the bracket is a cut or an index and checks the whole expression. -/
private def Document.receiver? (doc : Document) (dot : Position) : Option Surface.Expr := do
  let row := doc.row (dot.line + 1)
  let column := (doc.map.toPosition (Document.offset doc.map dot)).column + 1
  let stop ← row.findIdx? fun t => t.column == column && t.text == "."
  let mut depth := 0
  for k in [:stop] do
    let j := stop-1-k
    let text := row[j]!.text
    if text == ")" || text == "]" then depth := depth + 1
    else if depth > 0 then
      if text == "(" || text == "[" then depth := depth - 1
    else if text != "?" && text != "." then
      guard (Identifier.valid text)
      if j > 0 && row[j-1]!.text == "." then continue
      let tokens := (row.extract j stop).push {row[stop]! with text := "<eof>"}
      let (e,c) ← ((Surface.expression 1).finish {path := doc.path,tokens,logicalFrame := true}).toOption
      guard (c.pos == stop-j)
      return e
  none

private def Index.declared? (i : Index) (names : Symbols) : Surface.Expr → Option Core.Ty
  | .name t => do
    let s ← names[t.text]?
    guard (s.kind == .variable)
    i.calls.storageType? s.typeName
  | .propagate _ e => i.declared? names e
  | .call t _ => do
    let some c ← (i.calls.lookup t.text).toOption | none
    let [result] := c.successResults | none
    guard c.typeParams.isEmpty
    i.calls.storageType? (← result.type)
  | _ => none

/-- A dotted suffix following a cut or call has an empty leading component.
    Supply its receiver only for this lookup, preserving lexical bindings. -/
def Index.memberScope (i : Index) (doc : Document) (names : Symbols) (name : String) (start : Position) : Symbols := Id.run do
  unless name.startsWith "." do return names
  let some e := doc.receiver? start | return names
  let declared := i.declared? names
  let view := Id.run (i.calls.byteReceiver? (fun v => pure (declared v)) e)
  let some ty := view.map Prod.snd <|> declared e | return names
  return names.insertIfNew "" {name := "",kind := .variable,detail := "",typeName := recordName ty}

def Index.resolve? (i : Index) (p : Position) : Option (Symbol × Range) := do
  let t ← (i.doc.row (p.line+1)).find? fun t => contains (i.doc.span (t,t)) p
  let r := i.doc.span (t,t)
  if let some s := i.uses[r.start]? then return (s,r)
  guard (Identifier.valid t.text)
  let (name,start) := i.doc.before r.end
  let s ← i.lookup? (i.memberScope i.doc (i.scope p) name start) name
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
    names := (previous.getD i).memberScope i.doc names stem start
    let owner := String.intercalate "." parts.reverse
    if let some s := i.lookup? names owner <|> previous.bind (·.lookup? names owner) then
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
