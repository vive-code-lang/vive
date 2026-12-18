-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Source.TypeGroups
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Intrinsic
import Vive.Surface.Intrinsic.Values
import Vive.Source.LayoutQuery
import Vive.Source.StorageOps
import Vive.Surface.Frame.Family.Integer

/-! Read template names, place paths and literal rows. Calls and table
    arguments share this grammar before any collection is resolved. -/
namespace Vive.Surface.Frame
open scoped Pass.Recursion

namespace Family

/-- Rows and positional inputs retain the authored spelling of each
    component until the caller resolves the substituted place or code. -/
def cellLabel := readName (fun _ => placeWord)

@[inline] def cellFields := dottedFields (Token.operandName <$> cellLabel)

/-- A complete protected name can itself contain a dot. -/
def followsQuote (s : String) :=
  (Lexer.quoteEnd s (Lexer.ascii '`') (Lexer.Offset.first 0) 1 false).any fun end_ =>
    end_.1.val < s.utf8ByteSize

/-- Identify field and index syntax. Each reader chooses which other
    punctuation to restore, such as subtraction in an expression. -/
@[inline] def compoundCell (s : String) (mark : Char → Bool) :=
  let first := Lexer.byteAt s 0
  (Lexer.letter first || privateName s || (s.front == '`' && followsQuote s)) &&
    s.any (fun c => c == '[' || c == '.' || mark c) &&
    Lexer.bytePrefix s 0 first == 0

@[inline] def pathCell (s : String) (members := false) :=
  compoundCell s fun c => members && c == ':'

def placeCell (s : String) := placeWord s || pathCell s true

def memberKey (symbol : String) : Parse String := do
  let member ← take
  unless member.text == "*" || placeWord member.text do
    syntaxError member "expected a code member name or '*'"
  cellFields (symbol ++ "::" ++ member.text)

def indexKey : Parse String := do
  let i ← take
  let next ← peek
  if next.text == "." && Text.hasPair i.text ':' && pathCell i.text true then
    return ← cellFields i.text
  if next.text == "." || next.text == "::" then
    unless placeCell i.text do syntaxError i "expected a code family"
    let family ← cellFields i.text
    expect "::"
    return ← memberKey family
  unless placeCell i.text do discard (number i)
  return i.placeKey.text

structure NumberCell where
  last : Nat
  typeAt? : Option Nat
  number : Int

def NumberCell.spelling (v : NumberCell) (s : Cursor) :=
  integerSpelling (v.typeAt?.map fun i => (s.tokenAt (s.pos+i)).text) v.number

def NumberCell.admits (v : NumberCell) (s : Cursor) :=
  match v.typeAt? with
  | none => true
  | some i =>
    (StaticWord.integer? (s.tokenAt (s.pos+i)).text).any fun r => (Core.IntDomain.full r).contains v.number

/-- Recognize an integer stored as one cell, including its outer
    parentheses when a table or fragment is read back from source. -/
def numberCell? (s : Cursor) : Option NumberCell := do
  let text := fun i => (s.tokenAt (s.pos+i)).text
  let wrapped := text 0 == "("
  let first := wrapped.toNat
  let typed := text first != "-"
  if typed then guard (text (first+1) == "(")
  guard (Template.adjacent s.tokens (s.pos+first))
  let value := if typed then first+2 else first
  let neg := text value == "-"
  let digits := value+neg.toNat
  let n ← (number.value? (text digits)).map Int.ofNat
  let last := digits+typed.toNat+wrapped.toNat
  if typed then guard (text (digits+1) == ")")
  if wrapped then guard (text last == ")")
  return ⟨last,if typed then some first else none,if neg then -n else n⟩

/-- A substituted number occupies one token, including its type. -/
def indexNumber? (s : Cursor) : Option NumberCell :=
  let raw := s.tokenAt.text
  if raw.back == ')' then (primitiveCell? raw).map fun n => ⟨0,none,n⟩
  else numberCell? s

/-- A whole row operand keeps its integer type. An index uses its value. -/
def indexValue : Parse String := do
  let s ← get
  if let some n := indexNumber? s then
    unless s.tokenAt.text != "(" && n.admits s && n.number >= 0 do
      syntaxError s.tokenAt "expected a nonnegative integer index within its declared type"
    modify fun c => {c with pos := c.pos+n.last+1}
    return toString n.number
  indexKey

def index : Parse String := do
  if ← accept "@" then return "@" ++ (← indexValue)
  indexValue

/-- A space before a list starts the next bare template argument. -/
def nextIndex (bare : Bool) : Parse Bool := do
  if bare then
    let s ← get
    unless Template.adjacent s.tokens (s.pos-1) do return false
  accept "["

/-- An indexed place is substituted as written. Each use resolves the
    index in its own expression context. -/
def indices (stem : String) (bare : Bool) : Parse String := do
  let mut path := stem
  while ← nextIndex bare do
    let i ← index
    expect "]"
    path ← cellFields (path ++ "[" ++ i ++ "]")
  return path

/-- A field or index selects storage. A lone name can select a
    declaration, and a qualified code keeps its lexical family. -/
def placePath (root : Token) (path : String) :=
  match root.role with
  | .privateWord key _ => if path == root.text then path else key ++ path.drop root.text.length
  | _ => path

/-- The next cell or statement can itself start with a parenthesis. -/
@[inline] def opened : Parse Bool := do
  unless (← peek).text == "(" do return false
  unless (← peekAt 1).text == ".." do return false
  discard take
  discard take
  expect ")"
  return true

def qualified (root : Token) (symbol : String) (bare : Bool) : Parse String := do
  if ← accept "::" then return ← indices (← memberKey symbol) bare
  if ← opened then return symbol ++ "(..)"
  return placePath root (← indices symbol bare)

/-- Forward a bound table, expression or typed integer as one cell. Authored
    opening and closing delimiters are always separate tokens. -/
def groupCell (s : String) :=
  (s.front == '[' && s.back == ']') ||
    ((s.back == ')' || negativeCell s) && (s.front == '(' || (primitiveCell? s).isSome))

def value (bare := false) : Parse String := do
  let t ← take
  if Core.ByteLiterals.quoted t.text then
    if let .error e := Core.ByteLiterals.measure t.text then syntaxError t e
    return t.text
  if placeCell t.text then
    qualified t (← cellFields t.text) bare
  else if t.text.front.isDigit || groupCell t.text then
    return t.text
  else syntaxError t "expected a symbol, integer, or byte literal"

def tupleRow (s : Cursor) := s.tokenAt.text == "(" && (numberCell? s).isNone

def isolated (s : Cursor) (last : Nat) :=
  let i := s.pos - 1
  let left := s.pos == 0 || !Template.adjacent s.tokens i || ["[","(",","].contains s.tokens[i]!.text
  let right := !Template.adjacent s.tokens (s.pos+last) ||
    [",","]",")","<eof>"].contains (s.tokenAt (s.pos+last+1)).text
  left && right

/-- A static row contains values and typed integers. -/
def rowValue : Parse String := do
  let s ← get
  let t := s.tokenAt
  if t.text.front.isDigit then return (← take).text
  if Core.ByteLiterals.packed t.text then
    if let .error e := Core.ByteLiterals.decodePacked t.text then syntaxError t e
    return (← take).text
  if let some v := numberCell? s then
    unless isolated s v.last do syntaxError t "separate integer cells by space or comma"
    unless v.admits s do
      let name := s.tokenAt (s.pos+v.typeAt?.getD 0)
      syntaxError name <| if (StaticWord.integer? name.text).isSome
        then s!"'{v.number}' is outside {name.text}"
        else s!"expected a primitive integer type, found '{name.text}'"
    modify fun c => {c with pos := c.pos+v.last+1}
    return v.spelling s
  value

def series (item : Parse α) (more : Parse Bool) : Parse (Array α) := do
  let mut out := #[]
  repeat
    out := out.push (← item)
    unless ← more do break
  return out

/-- The first row establishes the width of a named table. Commas
    delimit rows, or cells inside a parenthesized row. -/
def moreTableCells : Parse Bool := do
  let t ← peek
  return t.text != "," && t.text != "<eof>"

def tableRow (cell := rowValue) : Parse (Array String) := do
  if tupleRow (← get) then
    expect "("
    let fields ← series cell (accept ",")
    expect ")"
    return fields
  series cell moreTableCells

def moreTableRows : Parse Bool := do
  unless ← accept "," do return false
  return (← peek).text != "<eof>"

def locatedRow (cell := rowValue) : Parse (Site × Array String) := do
  return ((← peek).toSite,← tableRow cell)

def tableLine (cell := rowValue) := series (locatedRow cell) moreTableRows

def tableName : Parse (Bool × Token) := do
  let exported ← accept "pub"
  expect "static"
  expect "table"
  return (exported, ← Parser.memberName "a static table")

def roleKey (key : String) := Source.memberName (unbraced key)

/-- A compile-time name must never replace an unquoted grammar word. -/
def keyword (word : String) :=
  Logical.contextual word || (word matches "val" | "pack" | "unpack" | "inject" | "dup" | "release") ||
    (Source.StorageOp.group? word matches some .word) ||
    valueIntrinsic word || (Intrinsic.integer? word).isSome || (Source.LayoutQuery.fromCall? word).isSome

def inputName (word : String) :=
  !keyword word && Identifier.valid (Source.memberName word) true

def inBraces (key : String) := key.front == '{' && key.back == '}'

def bracedName (key : String) := inBraces key && inputName (unbraced key)

/-- Quoting an ordinary identifier preserves its identity.
    Keywords and hyphenated names keep their escape in a lexical slot. -/
def bindingName (name : String) :=
  if privateName name then name else
  let key := Source.memberName name
  if Identifier.valid key && !keyword key then key else "`" ++ key ++ "`"

/-- An escaped word can name the same binding. Bare keywords
    keep the meaning given by their grammatical position. -/
@[inline] def operandKey (word : String) :=
  if word.front == '`' then bindingName word else word

def parameterKey (t : Token) :=
  if t.role matches .privateWord _ (some _) then t.text else bindingName t.placeKey.text

def parameter (joined : Bool) : Parse String := do
  let t ← readName fun _ word => inputName word || joined && privateName word
  return parameterKey t

def boundNames (names : List String) := names.filter (· != "_")

/-- A tuple separates names with commas. A plain header ends at 'in'. -/
def moreNames (tuple : Bool) : Parse Bool := do
  if tuple then return ← accept ","
  let next := (← peek).text
  return next != "in" && next != "<eof>"

def parameters (tuple joined : Bool) (index? : Option String) : Parse (Array String) := do
  let names ← series (parameter joined) (moreNames tuple)
  if tuple then expect ")"
  unless Vive.allDistinct (boundNames (index?.toList ++ names.toList)) do
    syntaxError (← peek) "duplicate family parameter"
  return names

def cells (read : Parse α) (arity : Nat) (out : Array α) (comma := true) : Parse (Array α) :=
  match arity with
  | 0 => pure out
  | n+1 => do
    if comma && !out.isEmpty then expect ","
    cells read n (out.push (← read)) comma

def readRow (cell : Parse α) (tuple : Bool) (arity : Nat) : Parse (Array α) := do
  if tuple then expect "("
  let out ← cells cell arity #[] tuple
  if tuple then expect ")"
  return out

abbrev row := readRow rowValue

def separator (multiline : Bool) (scalar := false) : Parse Bool := do
  if ← accept "]" then return false
  let next ← peek
  if scalar && next.text != "," && next.text != "<eof>" then return true
  expect ","
  if multiline && (← peek).line > next.line then
    if ← accept "]" then return false
  return true

def readLiteral (cell : Parse α) (arity : Nat) : Parse (Array (Array α)) := do
  let opening ← peek
  expect "["
  if ← accept "]" then return #[]
  let first ← peek
  let tuple := tupleRow (← get)
  series (readRow cell tuple arity) (separator (first.line > opening.line) (!tuple && arity == 1))

abbrev literal := readLiteral rowValue

/-- A supplied key and a private array can belong to different modules. -/
def indexSites (s : Cursor) (stop : Nat) : List IndexSite := Id.run do
  let mut keys := []
  for i in [s.pos+1:stop] do
    if s.tokens[i]!.text == "[" then
      let j := i+1 + (s.tokens[i+1]!.text == "@").toNat
      let selector := if i == s.pos+1 || i >= s.pos+3 && s.tokens[i-2]!.text == "::" then
          ((s.tokens.extract (s.pos+1) (i+1)).toList.map (·.toSite))
        else []
      let mut terms := []
      for k in [j+1:stop] do
        let t := s.tokens[k]!
        if t.text matches "[" | "]" then break
        terms := t.toSite :: terms
      let components? := if terms.isEmpty then none else some terms.reverse
      keys := {toSite := s.tokens[j]!.toSite, selector, components?} :: keys
  return keys.reverse

/-- The type selects the layout. The `..` supplies the scope for its
    labels, even when an earlier loop packed both into one cell. -/
def openingSite? (start : Cursor) (stop : Nat) : Option Site :=
  if start.pos + 3 < stop && start.tokens[stop - 1]!.text == ")" &&
      start.tokens[stop - 2]!.text == ".." then some start.tokens[stop - 2]!.toSite
  else if let .opening site := start.tokenAt.role then some site
  else none

def cellSite (s : Cursor) (stop : Nat) (value : String) : CellSite :=
  let first := s.tokenAt s.pos
  let role : CellRole := match first.role with
    | .privateWord key formal => if first.text == value then .privateWord key formal else .ordinary
    | .spelling _ | .composed _ =>
      if first.text == value then (first.privateSpelling? value).elim .ordinary .spelling else .ordinary
    | _ => .ordinary
  let inherited := match first.role with
    | .indexed keys => keys
    | _ => []
  let indices := if stop ≤ s.pos+1 then inherited else inherited ++ indexSites s stop
  -- A qualifier owns the name. Keep the suffix's assembly when they
  -- become one selected column.
  let part := if stop > s.pos+2 && s.tokens[s.pos+1]!.text == "." &&
      indices.isEmpty && (first.part matches .whole) then
    match s.tokens[stop-1]!.part with
    | .assembled file line _ => SourcePart.assembled file line first.ordinal
    | _ => first.part
  else first.part
  let role := (openingSite? s stop).elim role CellRole.opening
  {toSite := {first.toSite with part}, role, indices? := if indices.isEmpty then none else some indices}

def locatedValue : Parse (String × CellSite) := do
  let start ← get
  let value ← rowValue
  return (value,cellSite start (← get).pos value)

end Family

/-- Read a complete declaration, call or table row at its source location. -/
def DeclarationFamily.readLine (p : Parse α) (path line : String) (number : Nat) : Except String α := do
  let tokens ← lex path line number
  let (value,next) ← Pass.finish p {path,tokens}
  if next.pos+1 == tokens.size then return value
  let found := tokens[next.pos]!
  failAt path found.toSite "S_SYNTAX" s!"expected <eof>, found {found.text}"

end Vive.Surface.Frame
