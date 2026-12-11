-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.TextSync
import Lean.Data.Position
import Init.System.Uri
import Vive.Source.Rows
import Vive.Source.LineLexer
import Vive.Source.Targets
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Lexer

namespace Vive.Editor

open Lean (FileMap)
open Lean.Lsp (Location Range Position TextDocumentContentChangeEvent)
open Surface (Token)

/-- The editor uses the compiler's streaming LF reader. Lean's FileMap
    stores the start of each line and a final byte position at EOF. -/
def Document.nextLine (row : Vive.Source.Rows.Row) : Option String.Pos :=
  if row.slice.stopPos < row.slice.str.endPos then some ⟨row.after.byte⟩ else none

def Document.fileMap (text : String) : FileMap :=
  let starts := Vive.Source.Rows.collectWith text Document.nextLine {} #[0]
  {source := text, positions := starts.push text.endPos}

/-- UTF-16 uses two units above U+FFFF. Keeping both cursor walks here
    leaves Lean's declaration environment out of the editor tools. -/
def Document.units16 (c : Char) : UInt32 := if c.val ≤ 0xffff then 1 else 2

def Document.count16 (text : String) : Nat → String.Pos → Nat → Nat
  | 0, _, col => col
  | n+1, pos, col => Document.count16 text n (text.next pos) (col + (Document.units16 (text.get pos)).toNat)

def Document.lineStart (map : FileMap) (line : Nat) : String.Pos :=
  map.positions[line]?.getD (map.positions.back?.getD 0)

/-- Walk UTF-16 units directly in the original UTF-8 string. The
    second unit of a surrogate pair advances to the same byte
    boundary as the first. -/
def Document.advance (text : String) (pos : String.Pos) : Nat → String.Pos
  | 0 => pos
  | 1 => text.next pos
  | n+2 =>
    let next := text.next pos
    if Document.units16 (text.get pos) == 1 then Document.advance text next (n+1)
    else Document.advance text next n

def Document.offset (map : FileMap) (p : Position) : String.Pos :=
  let start := Document.lineStart map p.line
  if map.source.length == map.source.utf8ByteSize then ⟨start.byteIdx + p.character⟩
  else Document.advance map.source start p.character

/-- Apply a client edit to the current file map. As in Lean's LSP
    server, each replacement normalizes its own CRLF line endings. -/
def Document.applyChange (map : FileMap) : TextDocumentContentChangeEvent → FileMap
  | .rangeChange range text =>
    let source := map.source
    let first := source.extract 0 (Document.offset map range.start)
    let last := source.extract (Document.offset map range.end) source.endPos
    Document.fileMap (first ++ text.crlfToLf ++ last)
  | .fullChange text => Document.fileMap text.crlfToLf

def Document.applyChanges (changes : Array TextDocumentContentChangeEvent) (map : FileMap) :=
  changes.foldl Document.applyChange map

/-- Lexer sites count Unicode scalars from one. LSP positions count UTF-16
    units from zero. Keep that translation local to the document. -/
structure Document where
  path : String
  uri : String := System.Uri.pathToUri path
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

def Document.pos (d : Document) (line column : Nat) : Position :=
  let i := line - 1
  let n := column - 1
  let text := d.map.source
  if text.length == text.utf8ByteSize then ⟨i,n⟩
  else ⟨i,Document.count16 text n (Document.lineStart d.map i) 0⟩

def Document.bytePos (d : Document) (offset : String.Pos) : Position :=
  let p := d.map.toPosition offset
  d.pos p.line (p.column+1)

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

def referenceChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- Include a module qualifier or place path when completing the last
    component. The returned edit replaces the qualifier as well. -/
def Document.before (d : Document) (p : Position) : String × Position :=
  let prefix_ : Substring := ⟨d.map.source,0,Document.offset d.map p⟩
  let name := prefix_.takeRightWhile referenceChar
  (name.toString,d.bytePos name.startPos)

/-- Token bounds of the same-line receiver preceding a dotted suffix. -/
def Document.receiverBounds? (doc : Document) (dot : Position) : Option (Nat × Nat) := do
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
      return (j,stop)
  none

structure OpenCall where
  name : String
  callee : Token
  paren : Token
  argument : Nat
  explicit : Bool

/-- Find the innermost open call, skipping balanced argument expressions
    and optional concrete type arguments. -/
def Document.openCall (d : Document) (p : Position) : Option OpenCall := do
  let mut nesting := 0
  let mut argument := 0
  let mut target := none
  for line in [:p.line+1] do
    for t in (d.row (p.line+1-line)).reverse do
      if d.start t ≥ p then continue
      if let some paren := target then
        if t.text == ">" || t.text == ">>" then nesting := nesting + t.text.length
        else if nesting > 0 then
          if t.text == "<" then nesting := nesting - 1
        else
          guard (Identifier.valid t.text)
          let (name,point) := d.before (d.stop t)
          let row := d.row t.line
          let head := if name.startsWith "." then (d.receiverBounds? point).map (fun (j,_) => row[j]!.column) else none
          let start := head.getD (t.column + t.text.length - name.length)
          let prior := row.findRev? (·.column < start)
          -- A closing bracket can end a permit list before the callee.
          let explicit := prior.any fun w => ["invoke","try","isolated","]"].contains w.text
          return ⟨name,t,paren,argument,explicit⟩
      else
        match t.text with
        | ")" | "]" => nesting := nesting + 1
        | "(" => if nesting == 0 then target := some t else nesting := nesting-1
        | "[" => nesting := nesting-1
        | "," => if nesting == 0 then argument := argument+1
        | ";" | "{" | "}" => failure
        | _ => pure ()
  failure

/-- Calls with parentheses use the signature-help reader. On a physical
    instruction, the compiler selects the target by its operand position. -/
def Document.isCallee (d : Document) (t : Token) : Bool := Id.run do
  if let some paren := (d.row t.line).find? (fun k => k.column > t.column && k.text == "(") then
    if (d.openCall (d.stop paren)).any (fun c => c.callee.line == t.line && c.callee.column == t.column) then return true
  let stop := d.map.ofPosition ⟨t.line,t.column-1+t.text.length⟩
  -- The qualifier in 'call m.f' is only the start of a target operand.
  if d.map.source.get stop == '.' then return false
  let words := Source.lineTokens ⟨d.map.source,d.map.positions[t.line-1]!,stop⟩
  let (_,body) := Source.statement words
  return body.getLast? == some t.text && (Source.Targets.indices body).contains (body.length-1)

/-- Keep text after the replaced block outside any trailing line comment. -/
def Document.replacement (doc : Document) (range : Range) (text : String) (openLine : Bool) : String :=
  if openLine then
    let stop := doc.map.positions[range.end.line + 1]?.getD doc.map.source.endPos
    let rest := doc.map.source.extract (Document.offset doc.map range.end) stop
    if rest.trim.isEmpty then text else text ++ "\n"
  else text

end Vive.Editor
