-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Family.Template

/-! A static loop binds names or tuples from literals and visible declarations. -/
namespace Vive.Surface.Frame
open scoped Pass.Recursion

structure Family where
  names : Array String
  rows : Array (Array String)

namespace Family

/-- Declaration templates can see codes. A procedure can also enumerate
    fields once its record declarations have been resolved. -/
structure Scope where
  codes : Codes := {}
  fields? : String → Option (List (String × String)) := fun _ => none
  collection : String → String := id
  privateRoots : Nat → PrivateRoots := fun _ => .pure {}

def fieldRows (fields : List (String × String)) (indexed : Bool) : Array (Array String) :=
  fields.toArray.mapIdx fun i (field, _) => if indexed then #[field, toString i] else #[field]

def Scope.memberRows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) :
    Except String (Array (Array String)) :=
  match s.codes.group? name with
  | some group =>
    if tuple then CodeColumns.bindings s.codes group arity
    else .ok (group.members.map fun (member, _) => #[member])
  | none => match s.fields? name with
    | none => .error s!"unknown code family or record '{name}'"
    | some fields =>
      if tuple && arity != 2 then .error "expected a field name or (field, index)"
      else .ok (fieldRows fields tuple)

def Scope.rows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) :
    Except String (Array (Array String)) :=
  match s.codes.namedRows? name with
  | none => s.memberRows name tuple arity
  | some (.invalid error) => .error error
  | some (.table t) =>
    if (s.codes.group? name).isSome || (s.fields? name).isSome then .error s!"ambiguous collection '{name}'"
    else if t.width != arity then .error s!"static table '{name}' has {t.width} columns, found {arity} binders"
    else .ok t.rows

def indexSymbol (word : String) := placeName word || (Codes.qualified? word).isSome

def indexKey : Parse String := do
  let i ← take
  if ← accept ":" then
    unless Identifier.valid i.text do syntaxError i "expected a code family"
    expect ":"
    let member ← Parser.fieldLabel
    return i.text ++ "::" ++ member.text
  unless indexSymbol i.text do discard (number i)
  return i.text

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
    path ← referenceFields (path ++ "[" ++ i ++ "]")
  return path

def qualified (symbol : String) (bare : Bool) : Parse String := do
  if ← accept ":" then
    expect ":"
    let member ← take
    unless member.text == "*" || Identifier.valid member.text do
      syntaxError member "expected a code member name or '*'"
    return symbol ++ "::" ++ member.text
  indices symbol bare

/-- When a nested table forwards a place, the outer row has already
    joined its fields and indices into one cell. -/
def indexedCell (s : String) :=
  (Lexer.letter (Lexer.byteAt s 0) || privateName s) && s.contains '['

def placeCell (s : String) := placeName s || indexedCell s

def value (bare := false) : Parse String := do
  let t ← take
  if t.text.startsWith "\"" then
    if let .error e := Core.ByteLiterals.decode t.text then syntaxError t e
    return t.text
  if placeCell t.text then
    qualified (← referenceFields t.text) bare
  else if t.text.front.isDigit || (Codes.qualified? t.text).isSome then
    -- An enclosing static row may forward an already qualified code.
    return t.text
  else syntaxError t "expected a symbol, integer, or byte literal"

/-- Static rows also admit single infix tokens. Call payloads keep the value grammar. -/
def rowValue : Parse String := do
  let t ← peek
  if Parser.power t.text == 0 then value else
    let s ← get
    let next ← peekAt 1
    let i := s.pos - 1
    let left := s.pos == 0 || !Template.adjacent s.tokens i || ["[","(",","].contains s.tokens[i]!.text
    let right := !Template.adjacent s.tokens s.pos || [",","]",")","<eof>"].contains next.text
    if left && right then return (← take).text
    syntaxError t "expected a standalone infix operator"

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

def tableRow : Parse (Array String) := do
  if ← accept "(" then
    let fields ← series rowValue (accept ",")
    expect ")"
    return fields
  series rowValue moreTableCells

def moreTableRows : Parse Bool := do
  unless ← accept "," do return false
  return (← peek).text != "<eof>"

def locatedRow : Parse (Nat × Array String) := do
  return ((← peek).column,← tableRow)

def tableLine : Parse (Array (Nat × Array String)) := series locatedRow moreTableRows

def tableName : Parse Token := do
  expect "static"
  expect "table"
  identifier

/-- An enclosing expansion can join a braced name into one token
    or supply the private symbol of a statement fragment. -/
def joinedName (key : String) : Bool :=
  privateName key || (key.front == '{' && key.back == '}' && validName (unbraced key))

def parameter (joined : Bool) : Parse String := do
  if ← accept "{" then
    let name ← identifier
    expect "}"
    return "{" ++ name.text ++ "}"
  if joined && joinedName (← peek).text then return (← take).text
  return (← identifier).text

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

def parameters (tuple : Bool) (joined selection := false) : Parse (Array String) := do
  let names ← series (parameter joined) (moreNames tuple selection)
  if tuple then expect ")"
  unless Vive.allDistinct ((boundNames selection names.toList).map unbraced) do
    syntaxError (← peek) "duplicate family parameter"
  return names

/-- Only a comma immediately after the first binder introduces a position.
    Parenthesized tuples bind the fields of the row itself. -/
def index? (tuple joined : Bool) : Parse (Option String) := do
  let width := if (← peek).text == "{" then 3 else 1
  let next ← peekAt width
  if tuple || next.text != "," then return none
  let name ← parameter joined
  expect ","
  return some name

structure Binders where
  tuple : Bool
  index? : Option String
  fields : Array String

def Binders.names (b : Binders) := b.index?.elim b.fields fun i => #[i] ++ b.fields

def Binders.fresh (b : Binders) :=
  b.index?.isNone || Vive.allDistinct ((boundNames true b.names.toList).map unbraced)

def Binders.family (b : Binders) (rows : Array (Array String)) : Family :=
  ⟨b.names, if b.index?.isSome then rows.mapIdx (fun i fields => #[toString i] ++ fields) else rows⟩

def binders (joined : Bool) : Parse Binders := do
  let tuple ← accept "("
  let index ← index? tuple joined
  let fields ← parameters tuple joined true
  let b := Binders.mk tuple index fields
  unless b.fresh do syntaxError (← peek) "duplicate family parameter"
  return b

def cells (read : Parse α) (arity : Nat) (out : Array α) (comma := true) : Parse (Array α) :=
  match arity with
  | 0 => pure out
  | n+1 => do
    if comma && !out.isEmpty then expect ","
    cells read n (out.push (← read)) comma

def row (tuple : Bool) (arity : Nat) : Parse (Array String) := do
  if tuple then expect "("
  let out ← cells rowValue arity #[] tuple
  if tuple then expect ")"
  return out

def separator (multiline : Bool) (scalar := false) : Parse Bool := do
  if ← accept "]" then return false
  let next ← peek
  if scalar && next.text != "," && next.text != "<eof>" then return true
  expect ","
  if multiline && (← peek).line > next.line then
    if ← accept "]" then return false
  return true

def literal (arity : Nat) : Parse (Array (Array String)) := do
  let opening ← peek
  expect "["
  if ← accept "]" then return #[]
  let first ← peek
  let tuple := first.text == "("
  series (row tuple arity) (separator (first.line > opening.line) (!tuple && arity == 1))

/-- A declaration parameter may supply a literal list in place of a name.
    Its items use the ordinary row reader, including tuple arity checks. -/
def Scope.boundRows (s : Scope) (name : String) (tuple : Bool) (arity : Nat) :
    Except String (Array (Array String)) := do
  let source := s.collection name
  if source.front != '[' then return ← s.rows source tuple arity
  let path := name
  let tokens ← lexFrame path source 1
  return (← Pass.finish (literal arity <* expect "<eof>") {path,tokens}).1

def table (scope : Option Scope) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  if let some s := scope then
    unless (← peek).text == "[" do
      let group ← identifier
      match s.boundRows group.text (tuple || arity > 1) arity with
      | .ok rows => return rows
      | .error msg => syntaxError group msg
  literal arity

def rangeRows (lo hi : Nat) :=
  Array.ofFn fun (i : Fin (hi-lo)) => #[toString (lo+i.val)]

/-- A following row can start with a splice after a named selection. -/
def explicitRange (first next : Token) := next.text == ".." && first.line == next.line

def rangeBound (scope : Option Scope) (part : String) : Parse Nat := do
  let value ← take
  let text := (scope.map fun s => if Identifier.valid value.text then s.collection value.text else value.text).getD value.text
  let bound := {value with text}
  unless text.front.isDigit do syntaxError bound s!"expected a literal static range {part}"
  number bound

def selection (scope : Option Scope) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  let first ← peek
  unless first.text == ".." || explicitRange first (← peekAt 1) do return ← table scope tuple arity
  let lo ← if first.text == ".." then pure 0 else rangeBound scope "start"
  let dots ← take
  unless arity == 1 do syntaxError dots "a static range binds one name"
  return rangeRows lo (← rangeBound scope "limit")

/-- Stop at the selector so outer bindings cannot replace a new binder. -/
def loopHead (joined splice : Bool) : Parse Binders := do
  expect "static"
  expect (if splice then "expand" else "for")
  let b ← binders joined
  expect "in"
  return b

end Family

def familyHeader (scope : Option Family.Scope) (splice := false) : Parse Family := do
  let b ← Family.loopHead scope.isSome splice
  let rows ← Family.selection scope b.tuple b.fields.size
  return b.family rows

/-- Read a complete declaration, call or table row at its source location. -/
def DeclarationFamily.readLine (p : Parse α) (path line : String) (number : Nat) : Except String α := do
  let tokens ← lexFrame path line number
  let (value,next) ← Pass.finish p {path,tokens}
  if next.pos+1 == tokens.size then return value
  let found := tokens[next.pos]!
  failAt path found.toSite "S_SYNTAX" s!"expected <eof>, found {found.text}"

end Vive.Surface.Frame
