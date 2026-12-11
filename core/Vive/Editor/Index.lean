-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.LanguageFeatures
import Vive.Identifier.Qualified
import Vive.Editor.Document
import Vive.Surface.Syntax
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.CallScope.Views

namespace Vive.Editor

open Lean (Json toJson)
open Lean.Lsp (Location Range Position SymbolKind)
open Surface (Token)

structure Symbol where
  name : String
  /-- The declaration key before a local spelling abbreviates it. -/
  target : String := name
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

def Document.moduleSymbol (d : Document) (name : Token) : Symbol :=
  d.symbol name .module ("module " ++ name.text)

abbrev Symbols := Std.HashMap String Symbol
abbrev SymbolLookup := String → Option Symbol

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

def Document.fileScope (d : Document) : Range := ⟨⟨0,0⟩,⟨d.rows.size,0⟩⟩

/-- Keep module qualifiers separate from procedure keys. An ordinary
    call and the first component of a qualified call can share a name. -/
def Index.qualifier (i : Index) (name : String) (symbol : Option Symbol) : Index :=
  let locals := if name.isEmpty then i.locals else
    symbol.elim i.locals fun s => i.locals.push ⟨{s with name},i.doc.fileScope⟩
  {i with locals}

def contains (r : Range) (p : Position) : Bool := r.start ≤ p && p < r.end

def Index.scope (i : Index) (p : Position) : Symbols :=
  i.locals.foldl (fun visible b => if contains b.scope p then visible.insert b.symbol.name b.symbol else visible) i.globals

/-- A cursor query needs only one name. Search the latest binding first,
    without copying the full completion table for each occurrence. -/
def Index.visible? (i : Index) (p : Position) (name : String) : Option Symbol :=
  let b := i.locals.findRev? fun b => b.symbol.name == name && contains b.scope p
  b.map (·.symbol) <|> i.globals[name]?

/-- A slot may share a name with a procedure. In a call, only
    procedure bindings compete with the enclosing global. -/
def Index.callee? (i : Index) (p : Position) (name : String) : Option Symbol :=
  let b := i.locals.findRev? fun b => b.symbol.kind == .function && b.symbol.name == name && contains b.scope p
  b.map (·.symbol) <|> (i.globals[name]?).filter (·.kind == .function)

def Index.tokenScope (i : Index) (p : Position) (t : Token) (word : String)
    (names : SymbolLookup) : SymbolLookup := fun key => do
  let s ← names key
  if key == word && (s.kind == .variable || s.kind == .module) && i.doc.isCallee t then
    return (i.callee? p key).getD s
  return s

def Index.lookup? (i : Index) (visible : SymbolLookup) (name : String) : Option Symbol := do
  if let some s := visible name then return s
  let base :: fields := name.splitOn "." | none
  -- A qualified signature member can itself be a record. Resolve the
  -- named place before traversing its stored fields.
  let mut path := base
  let mut owner := visible path
  for f in fields do
    path := path ++ "." ++ f
    owner := (owner.bind fun s => (i.fields[s.typeName]?).bind (·[f]?)) <|> visible path
  owner

/-- An imported name wins over receiver syntax. For a named place or
    field, use the same method lookup as the compiler. -/
def Index.resolveCall? (i : Index) (callee : Token) (name : String) : Option (String × Symbol) := do
  let p := i.doc.start callee
  if let some s := i.callee? p name then return (name,s)
  guard (name.contains '.')
  let typeOf := fun key => do
    let place ← i.lookup? (i.visible? p) key
    guard (place.kind == .variable || place.kind == .field)
    return place.typeName
  let find := fun key => (i.callee? p key).map fun _ => key
  let result : Except String _ := i.calls.receiverTarget? {callee with text := name} {path := i.doc.path,tokens := #[]}
    (pure ∘ typeOf) (fun _ => pure none) (pure ∘ find)
  let some (_,target) ← result.toOption | none
  return (target,← i.callee? p target)

def recordName : Core.Ty → String
  | .ref t => recordName t
  | .packedBytes _ (.packet id) => id.val
  | .named n _ => n
  | t => if Surface.Frame.Callables.byteStorage t then "bytes" else t.spelling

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

private def Index.declared? (i : Index) (names : SymbolLookup) : Surface.Expr → Option Core.Ty
  | .name t => do
    let s ← names t.text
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
def Index.memberScope (i : Index) (doc : Document) (names : SymbolLookup) (name : String) (start : Position) : SymbolLookup := Id.run do
  unless name.startsWith "." do return names
  let some e := doc.receiver? start | return names
  let declared := i.declared? names
  let view := Id.run (i.calls.byteReceiver? (fun v => pure (declared v)) e)
  let some ty := view.map Prod.snd <|> declared e | return names
  return fun key => names key <|>
    if key.isEmpty then some {name := "",kind := .variable,detail := "",typeName := recordName ty} else none

def Index.resolveToken? (i : Index) (t : Token) (p : Position) (visible : SymbolLookup) : Option (Symbol × Range) := do
  let r := i.doc.span (t,t)
  if let some s := i.uses[r.start]? then return (s,r)
  guard (Identifier.valid t.text)
  let (name,start) := i.doc.before r.end
  if name.contains '.' && i.doc.isCallee t then
    if let some (_,s) := i.resolveCall? t name then return (s,⟨start,r.end⟩)
  let scope := i.tokenScope p t name visible
  let s ← i.lookup? (i.memberScope i.doc scope name start) name
  return (s,⟨start,r.end⟩)

def Index.resolve? (i : Index) (p : Position) : Option (Symbol × Range) := do
  let t ← (i.doc.row (p.line+1)).find? fun t => contains (i.doc.span (t,t)) p
  i.resolveToken? t p (i.visible? p)

/-- Keep shadowing bindings for the words being searched. A qualified
    receiver can still look up any other name in the original scope. -/
def Index.withLocalNames (i : Index) (names : Std.HashSet String) : Index :=
  {i with locals := i.locals.filter fun b => names.contains b.symbol.name}

/-- A declaration can be visible under several names, even in one file.
    Collect candidate words, then disambiguate each use in its own scope. -/
def Index.references (i : Index) (target : Symbol) (definition : Location) : Array Location := Id.run do
  -- Several generated procedures can share one source range.
  let same := fun (s : Symbol) => s.target == target.target && s.location == some definition
  let mut names := Std.HashSet.ofList [Identifier.short target.name]
  for (n,s) in i.globals do
    unless same s do continue
    let short := Identifier.short n
    names := names.insert short
    -- Either part of Type_method may itself contain underscores.
    -- Receiver lookup below decides which suffixes actually refer here.
    if s.kind == .function then
      let parts := short.splitOn "_"
      for j in [1:parts.length] do names := names.insert ("_".intercalate (parts.drop j))
  let bindings := i.locals.filter fun b => same b.symbol
  for b in bindings do names := names.insert (Identifier.short b.symbol.name)
  let localVariable := target.kind == .variable
  let narrowed := if localVariable then i else i.withLocalNames names
  let mut found := #[]
  for row in i.doc.rows do
    for t in row do
      unless names.contains t.text do continue
      let p := i.doc.start t
      -- An untracked variable use can only resolve inside its binding.
      if localVariable && !i.uses.contains p && !bindings.any (fun b => contains b.scope p) then continue
      let lookup := fun key => (if names.contains key then narrowed else i).visible? p key
      let some (s,r) := i.resolveToken? t p lookup | continue
      let loc : Location := ⟨i.doc.uri,r⟩
      if same s && loc != definition then found := found.push loc
  return found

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
  if let some (owner,_) := Identifier.qualified stem then
    let lookup := (previous.getD i).memberScope i.doc (names[·]?) stem start
    if let some s := i.lookup? lookup owner <|> previous.bind (·.lookup? lookup owner) then
      let fields := i.fields[s.typeName]? <|> previous.bind (·.fields[s.typeName]?)
      if let some fields := fields then
        for (name,f) in fields do names := names.insert (owner ++ "." ++ name) f
  let candidates := names.toList.filter fun (n,_) => n.startsWith stem
  return toJson <| (candidates.mergeSort (fun a b => a.1 < b.1)).map fun (name,s) =>
    Json.mkObj [("label",toJson name),("detail",toJson s.detail),("kind",toJson (completionKind s.kind)),
      ("textEdit",toJson ({range := r,newText := name} : Lean.Lsp.TextEdit))]

def Index.outline (i : Index) : Json :=
  let own := i.globals.toList.filterMap fun (name,s) =>
    if s.target == name && s.location.any (·.uri == i.doc.uri) then some s else none
  toJson <| (own.mergeSort (fun a b => a.range.start < b.range.start)).map fun s =>
    Lean.Lsp.DocumentSymbol.mk {
      name := s.target,detail? := some s.detail,kind := s.kind
      range := s.range,selectionRange := s.location.get!.range}

end Vive.Editor
