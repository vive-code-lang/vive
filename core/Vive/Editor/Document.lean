-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init.System.Uri
import Vive.Editor.FileMap
import Vive.Source.LineLexer
import Vive.Source.Targets
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Lexer

namespace Vive.Editor

open Lean.Lsp (Location Range Position)
open Surface (Token)

/-- Finish encoding ASCII punctuation left literal by the path converter.
    Its platform-specific path normalization and percent escapes stay intact. -/
private def fileUri (path : String) :=
  let uri := System.Uri.pathToUri path
  let raw := fun c => c matches '"' | '<' | '>' | '\\' | '^' | '`' | '{' | '|' | '}'
  if !uri.any raw then uri else uri.foldl (fun s c =>
    if raw c then s ++ "%" ++ System.Uri.UriEscape.uriEscapeAsciiChar.uInt8ToHex c.toNat.toUInt8
    else s.push c) ""

/-- Lexer sites count Unicode scalars from one. LSP positions count UTF-16
    units from zero. Keep that translation local to the document. -/
structure Document where
  path : String
  uri : String := fileUri path
  map : FileMap
  rows : Array (Array Token)
  deriving Inhabited

def Document.ofMap (path : String) (map : FileMap) : Document := Id.run do
  let text := map.source
  let mut rows := Array.replicate map.positions.size #[]
  let tokens := Surface.lex path text 1
  if let .ok ts := tokens then
    for t in ts do
      unless t.text == "<eof>" do rows := rows.modify (t.line-1) (·.push t)
  else
    -- Preserve completion on intact lines around an unfinished literal.
    for (line,i) in (text.splitOn "\n").zipIdx do
      if let .ok ts := Surface.lex path line (i+1) then rows := rows.set! i ts.pop
  return {path,map,rows}

def Document.parse (path text : String) : Document :=
  Document.ofMap path (Document.fileMap text)

def Document.pos (d : Document) (line column : Nat) : Position :=
  if d.map.wide.isEmpty then ⟨line-1,column-1⟩ else
    let stop := d.map.atScalar line column
    ⟨line-1,stop.utf16 - (d.map.origin (line-1)).utf16⟩

def Document.start (d : Document) (t : Token) := d.pos t.line t.column
def Document.stop (d : Document) (t : Token) := t.atEnd d.pos
def Document.span (d : Document) (ts : Token × Token) : Range := ⟨d.start ts.1,d.stop ts.2⟩
def Document.atToken (d : Document) (t : Token) : Location := ⟨d.uri,d.span (t,t)⟩
def Document.row (d : Document) (line : Nat) := d.rows[line-1]?.getD #[]

def Document.findName (d : Document) (name : String) (line column : Nat) : Option Token :=
  (d.row line).findSome? fun t => do
    guard (t.column >= column && name.startsWith t.text)
    let at_ : String.Pos := ⟨(d.map.atScalar t.line t.column).byte⟩
    guard (d.map.source.extract at_ (at_ + name) == name)
    return {t with text := name,width := name.length}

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
    select the spelling after it, even for `fn fn` and `proc proc`. -/
def Document.afterProc? (d : Document) (name : String) (line column : Nat) : Option (Token × Token) := do
  let row := d.row line
  let i ← row.findIdx? fun t => t.column >= column && t.text != "pub" && t.text != "private"
  let keyword ← row[i]?
  guard (keyword.text == "proc" || keyword.text == "fn")
  d.nameSpan? name (line-1) (i+1)

def Document.findProcedure (d : Document) (name : String) (line column : Nat) : Option (Token × Token) :=
  d.afterProc? name line column <|> (d.findName name line column).map fun t => (t,t)

def Document.atSpan (d : Document) (ts : Token × Token) : Location := ⟨d.uri,d.span ts⟩

def nameToken (t : Token) := t.text.front == '`' || Identifier.valid t.text

/-- Find the first component of a dotted name. A leading dot after
    an indexed or call receiver belongs to the selected suffix. -/
def pathStart (row : Array Token) : Nat → Nat
  | 0 => 0
  | n+1 => if row[n]!.text != "." then n+1 else
    match n with
    | 0 => 0
    | i+1 => if nameToken row[i]! then pathStart row i else i+1

@[inline] def pathName (row : Array Token) (n : Nat) (part : String) : String × Nat :=
  let j := pathStart row n
  let name := if j == n then part else
    let base := row.foldl (fun s u => s ++ u.unquoted.text) "" (start := j) (stop := n)
    base ++ part
  (name,j)

/-- Keep source coordinates while matching decoded components. -/
def Document.nameAt (d : Document) (t : Token) (part := t.unquoted.text) (row := d.row t.line) : String × Position :=
  let n := Analysis.partitionPoint row (·.column < t.column)
  let (name,j) := pathName row n part
  (name,d.start (if j == n then t else row[j]!))

open Surface.Frame.Logical in
/-- A parenthesized value can itself receive a selector. -/
def receiverStart? (row : Array Token) (stop : Nat) : Option Nat := do
  let mut depth := 0
  for k in [:stop] do
    let j := stop-1-k
    let text := row[j]!.text
    if text == ")" || text == "]" then depth := depth + 1
    else if depth > 0 then
      if text == "(" || text == "[" then depth := depth - 1
      if depth == 0 && text == "(" then
        if j == 0 then return j
        let prev := row[j-1]!
        if !nameToken prev && !(prev.text matches ">" | ">>") then return j
        if Calls.reserved.contains prev.text && (j == 1 || Calls.inlineStart row 0 stop == j-1) then return j
    else if text != "?" && text != "." then
      guard (nameToken row[j]!)
      if j > 0 && row[j-1]!.text == "." then continue
      return j
  none

/-- Token bounds of the same-line receiver preceding a dotted suffix. -/
def Document.receiverBounds? (doc : Document) (dot : Position) : Option (Nat × Nat) := do
  let row := doc.row (dot.line + 1)
  let column := (doc.map.site (Document.offset doc.map dot)).column
  let stop ← row.findIdx? fun t => t.column == column && t.text == "."
  return (← receiverStart? row stop,stop)

structure OpenCall where
  name : String
  callee : Token
  paren : Token
  argument : Nat
  explicit : Bool

/-- Find the innermost open call, skipping balanced argument expressions
    and optional concrete type arguments. -/
def Document.openCall (d : Document) (p : Position) (inserted : Option Token := none)
    (rowAt : Nat → Array Token := d.row) : Option OpenCall := do
  let mut nesting := 0
  let mut argument := 0
  let mut target := inserted
  for line in [:p.line+1] do
    let row := rowAt (p.line+1-line)
    let stop := if line == 0 then Analysis.partitionPoint row (fun t => d.start t < p) else row.size
    for j in [:stop] do
      let t := row[stop-1-j]!
      if let some paren := target then
        if t.text == ">" || t.text == ">>" then nesting := nesting + t.text.length
        else if nesting > 0 then
          if t.text == "<" then nesting := nesting - 1
        else
          guard (nameToken t)
          let (name,first) := pathName row (stop-1-j) t.unquoted.text
          let start := if row[first]!.text == "." then (receiverStart? row first).getD first else first
          let explicit := start > 0 && row[start-1]!.text == "invoke"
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

open Surface.Frame.Logical in
private def operationAt (row : Array Token) (t : Token) :=
  let ts := row.push (t.toSite.token "<eof>")
  let test := Calls.tested? ts 0
  let stop := if test.isSome then Calls.segmentEnd ts 0 test else row.size
  if stop < row.size && row[stop]!.column < t.column then
    (ts,Calls.statement ts stop row.size,row.size)
  else (ts,Calls.statement ts 0 stop test,stop)

open Surface.Frame.Logical in
/-- A call without parentheses opens at its first argument. -/
def Document.bareCall (d : Document) (t : Token) : Option OpenCall := do
  let row := d.row t.line
  guard (row[0]?.any (·.column < t.column))
  let (ts,op,limit) := operationAt row t
  let first ← Calls.first? ts op limit
  let arg := ts[first]!
  guard (arg.column ≤ t.column && Calls.atom ts first)
  d.openCall (d.start arg) (some (arg.toSite.token "("))

/-- Calls with parentheses use the signature-help reader. On a physical
    instruction, the compiler selects the target by its operand position. -/
def Document.isCallee (d : Document) (t : Token) : Bool := Id.run do
  let row := d.row t.line
  if let some paren := row.find? (fun k => k.column > t.column && k.text == "(") then
    if (d.openCall (d.stop paren)).any (fun c => c.callee.line == t.line && c.callee.column == t.column) then return true
  let stop : String.Pos := ⟨(d.map.atScalar t.line (t.column+t.text.length)).byte⟩
  -- The qualifier in 'call m.f' is only the start of a target operand.
  if d.map.source.get stop == '.' then return false
  let words := Source.lineTokens ⟨d.map.source,⟨(d.map.origin (t.line-1)).byte⟩,stop⟩
  let (_,body) := Source.statement words
  if body.contains "invoke" then
    let (ts,op,limit) := operationAt row t
    let k := Surface.Frame.Logical.Calls.callee ts op limit
    if op < k && k < limit then return d.start row[k]! == (d.nameAt t).2
  return (Source.Targets.indices body).contains (body.length-1) &&
    body.getLast? == some (d.nameAt t).1

end Vive.Editor
