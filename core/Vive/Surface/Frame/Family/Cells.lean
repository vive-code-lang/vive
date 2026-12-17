-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Source.TypeGroups
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Frame.Family.Template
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

/-- Forward a joined code as one cell. Only fields and indices need
    to be split back into tokens before the code reader runs. -/
@[inline] def pathCell (s : String) (members := false) :=
  let first := Lexer.byteAt s 0
  (Lexer.letter first || privateName s || (s.front == '`' && followsQuote s)) &&
    s.any (fun c => c == '[' || c == '.' || (members && c == ':')) &&
    Lexer.bytePrefix s 0 first == 0

def placeCell (s : String) := placeWord s || pathCell s true

def memberKey (symbol : String) : Parse String := do
  let member ← take
  unless member.text == "*" || placeWord member.text do
    syntaxError member "expected a code member name or '*'"
  cellFields (symbol ++ "::" ++ member.text)

def indexKey : Parse String := do
  let i ← take
  let next ← peek
  if next.text == "." || next.text == "::" then
    unless placeWord i.text do syntaxError i "expected a code family"
    let family ← cellFields i.text
    expect "::"
    return ← memberKey family
  unless placeCell i.text do discard (number i)
  return i.placeKey.text

def index : Parse String := do
  if ← accept "@" then return "@" ++ (← indexKey)
  indexKey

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

/-- A field or index selects storage. A lone name can still supply
    grammar, and a qualified code keeps its lexical family. -/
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
  (s.front == '[' && s.back == ']') || (s.back == ')' && (s.front == '(' || (primitiveCell? s).isSome))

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
@[inline] def readNumeral? (s : Cursor) (digits? : Token → Option α)
    (finish : Nat → Option Nat → Bool → α → β) : Option β := do
  let text := fun i => (s.tokenAt (s.pos+i)).text
  let wrapped := text 0 == "("
  let first := wrapped.toNat
  let typed := text first != "-"
  if typed then guard (text (first+1) == "(")
  guard (Template.adjacent s.tokens (s.pos+first))
  let value := if typed then first+2 else first
  let neg := text value == "-"
  let digits := value+neg.toNat
  let n ← digits? (s.tokenAt (s.pos+digits))
  let last := digits+typed.toNat+wrapped.toNat
  if typed then guard (text (digits+1) == ")")
  if wrapped then guard (text last == ")")
  return finish last (if typed then some first else none) neg n

def numberCell? (s : Cursor) : Option NumberCell :=
  readNumeral? s (fun t => (number.value? t.text).map Int.ofNat) fun last kind neg n =>
    ⟨last,kind,if neg then -n else n⟩

def tupleRow (s : Cursor) := s.tokenAt.text == "(" && (numberCell? s).isNone

def isolated (s : Cursor) (last : Nat) :=
  let i := s.pos - 1
  let left := s.pos == 0 || !Template.adjacent s.tokens i || ["[","(",","].contains s.tokens[i]!.text
  let right := !Template.adjacent s.tokens (s.pos+last) ||
    [",","]",")","<eof>"].contains (s.tokenAt (s.pos+last+1)).text
  left && right

/-- A supplied numeral still has one column, an issuer and a sign. -/
def openNumber? (s : Cursor) (supplied : Token → Bool) : Option (Nat × Token) := do
  let (last,kind,neg,t) ← readNumeral? s (fun t => if supplied t then some t else none)
    fun last kind neg t => (last,kind,neg,t)
  let ty := kind.map fun i => (s.tokenAt (s.pos+i)).text
  guard (ty.all (fun name => (StaticWord.integer? name).isSome) && isolated s last)
  let value := (if neg then "-" else "") ++ t.text
  let value := ty.elim value fun name => name ++ "(" ++ value ++ ")"
  return (last,{t with text := "(" ++ value ++ ")"})

/-- Static rows also admit single infix tokens. Call payloads keep the value grammar. -/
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
  if Parser.power t.text == 0 then value
  else if isolated s 0 then return (← take).text
  else syntaxError t "expected a standalone infix operator"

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

/-- A protected parameter keeps its spelling for substitution, including
    when its name is also a Boolean literal. -/
def inputName (word : String) :=
  !booleanWord word && Identifier.valid (Source.memberName word) true

def inputLabel := readName (fun _ => inputName)

def inBraces (key : String) := key.front == '{' && key.back == '}'

def bracedName (key : String) := inBraces key && inputName (unbraced key)

/-- An enclosing expansion can join a braced name into one token
    or supply the private symbol of a statement fragment. -/
def joinedName (key : String) :=
  privateName key || bracedName key

/-- A mark covering an entire hole keeps the braced key
    independent from its bare spelling. A selected place can mark an
    already braced name. A pending input retains its own layer. -/
def wholeHole? (t : Token) : Option String :=
  if let .composed [(0,m)] := t.role then
    if (privateName t.text || m.spelling?.isSome) && m.width == t.text.length then
      some (if m.pending?.isNone && inBraces t.text then t.text else "{" ++ t.text ++ "}")
    else none
  else none

/-- A bare input or an explicit use of this name in an earlier
    invocation still identifies its operand. A differently named
    hole can relay the literal. -/
def earlierOperand (name : String) (site? : Option (String × Nat))
    (uses : List ((String × Nat) × String)) :=
  uses.any fun (owner,key) =>
    site?.all (· != owner) && (key.front != '{' || roleKey key == roleKey name)

/-- A column shadowing an inherited role binds the name written in the body. -/
def parameterKey (t : Token) : String := Id.run do
  if t.role matches .privateWord _ (some _) then return t.text
  -- A marker received through a relay still identifies an operand.
  -- A bare binder gives the supplied literal its own column name.
  if t.text.front == '`' then
    if let .composed [(0,m)] := t.role then
      if let some (.via _ ((site,key)::prior)) := m.pending? then
        if m.width == t.text.length && key.front != '{' && !earlierOperand t.text (some site) prior then
          return t.text
  return (wholeHole? t).getD t.placeKey.text

def parameter (joined : Bool) : Parse String := do
  let t ← peek
  if t.text == "{" then
    let _ ← take
    let name ← inputLabel
    expect "}"
    return parameterKey {t with text := "{" ++ name.text ++ "}"}
  if joined && joinedName t.text then return parameterKey (← take)
  return parameterKey (← inputLabel)

def boundNames (selection : Bool) (names : List String) : List String :=
  if selection then names.filter (· != "_") else names

/-- Commas separate parenthesized names. A plain static header ends at
    'in', so it can bind several names without punctuation. -/
def moreNames (tuple selection : Bool) : Parse Bool := do
  if tuple then return ← accept ","
  if selection then
    let next := (← peek).text
    return next != "in" && next != "<eof>"
  return false

/-- A projected identifier still names its private root and any
    supplied suffix. Read those spellings once across the header. -/
def columnRoots (s : Cursor) (count : Nat) : Std.HashMap String String := Id.run do
  let mut roots : Std.HashMap String String := {}
  let mut left := count
  for i in [:s.pos] do
    let t := s.tokens[s.pos-1-i]!
    if t.text matches "," | ")" | "{" | "}" then continue
    if privateName t.text then
      let written := match t.role with
        | .composed ((0,m)::_) => m.spelling?.map (· ++ t.text.drop m.width)
        | _ => t.privateSpelling? t.text
      if let some name := written then roots := roots.insert t.text (roleKey name)
    left := left-1
    if left == 0 then break
  return roots

def columnRole (roots : Std.HashMap String String) (name : String) :=
  let key := roleKey name
  if key.front == '{' then roleKey key else roots.getD key key

def parameters (tuple : Bool) (joined selection written := false)
    (index? : Option String := none) : Parse (Array String) := do
  let names ← series (parameter joined) (moreNames tuple selection)
  if tuple then expect ")"
  -- Establish shadowing before checking the resolved column names.
  if written then pure names else do
    let s ← get
    let columns := boundNames selection (index?.toList ++ names.toList)
    let key := if selection && joined && !columns.tail.isEmpty then
        columnRole (columnRoots s (names.size + index?.isSome.toNat))
      else roleKey
    unless Vive.allDistinct (columns.map key) do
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
def indexSites (s : Cursor) (stop : Nat) : List Site := Id.run do
  let mut keys := []
  for i in [s.pos+1:stop] do
    if s.tokens[i]!.text == "[" then
      let j := i+1 + (s.tokens[i+1]!.text == "@").toNat
      keys := s.tokens[j]!.toSite :: keys
  return keys.reverse

def cellSite (s : Cursor) (stop : Nat) (value : String) : CellSite :=
  let first := s.tokenAt s.pos
  let role : CellRole := match first.role with
    | .privateWord key formal => if first.text == value then .privateWord key formal else .ordinary
    | .spelling _ | .composed _ =>
      if first.text == value then (first.privateSpelling? value).elim .ordinary .spelling else .ordinary
    | .catalog place cell _ => .catalog place cell
    | _ => .ordinary
  let inherited := match first.role with
    | .indexed keys | .catalog _ _ keys => keys
    | _ => []
  let indices := if stop ≤ s.pos+1 then inherited else inherited ++ indexSites s stop
  {toSite := first.toSite, role, indices? := if indices.isEmpty then none else some indices}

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
