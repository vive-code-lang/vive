-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.SourceSlots.Names
import Vive.Surface.Lexer.ASCII

/-! Located spellings shared by readers, diagnostics and checked declarations. -/
namespace Vive.Surface

/-- A private root can also name a literal role, type or procedure. -/
structure Frame.LocalMark where
  width : Nat
  /-- A private place keeps its authored spelling for roles and types. -/
  spelling? : Option String := none
  deriving Repr, DecidableEq

abbrev Frame.LocalMarks := List (Nat × Frame.LocalMark)

/-- An inferred index has the range's printed position. Its path
    through earlier template arguments selects the original token. -/
inductive SourcePart where
  | whole
  | grouped (offset : Nat)
  | caller
  | argument (parent : SourcePart) (key : String) (offset : Nat)
  /-- A fragment assembled this root. Its first component still chooses nominal scope. -/
  | assembled (file : String) (line ordinal : Nat)
  deriving Inhabited, Repr, DecidableEq

structure Site where
  line : Nat
  column : Nat
  part : SourcePart := .whole
  /-- Column before static blocks are dedented. Template origins use this position. -/
  sourceColumn : Nat := column
  /-- A complete name supplied by a static row keeps the row cell's lexical site. -/
  sourceLine : Nat := line
  deriving Inhabited, Repr, DecidableEq

@[inline] def Site.ordinal (s : Site) :=
  match s.part with
  | .grouped i | .assembled _ _ i => i
  | _ => 0

def Site.atPosition (line column : Nat) : Site := {line,column}

/-- Keep the family and field through lexical resolution. -/
structure ColumnName where
  family : String
  field : String
  deriving Repr, DecidableEq

def ColumnName.qualified (col : ColumnName) := col.family ++ "." ++ col.field

/-- A worker binds after outer selections. A forwarded role can
    also have a private alias in its statement template. -/
structure Frame.WorkerRead where
  line : Nat
  alias? : Option String := none
  deriving Repr, DecidableEq

/-- A selected word can have a different lexical and physical name. -/
inductive Frame.CellRole where
  | ordinary
  | opening (site : Site)
  | privateWord (place : String) (formal : Option Frame.WorkerRead := none)
  | spelling (name : String)
  deriving Repr, DecidableEq

/-- A packed index retains the worker’s selector and the sites
    of the key and any components that complete it. -/
structure Frame.IndexSite extends Site where
  selector : List Site := []
  components? : Option (List Site) := none
  deriving Repr, DecidableEq

structure Frame.CellSite extends Site where
  role : Frame.CellRole := .ordinary
  indices? : Option (List Frame.IndexSite) := none
  deriving Repr, DecidableEq

def Frame.CellSite.place (s : Frame.CellSite) (value : String) :=
  match s.role with
  | .privateWord key _ => key
  | _ => value

abbrev Frame.RangeCells := List (String × String × Option Frame.CellSite)

/-- Column names and the printed line of their binder, innermost first. -/
abbrev Frame.RowHeaders := List (Array String × Nat)

/-- A range chooses its operands after static row expansion. Keep the
    selections and renamings in the order a written name sees them. -/
inductive RangeStep where
  | select (cells : Frame.RangeCells) (headers : Frame.RowHeaders)
  | copy (line : Nat) (stamp : String)
  deriving Repr, DecidableEq

/-- Resolved names retain their authored spelling, the lexical site of
    a qualified selector or the family and field of a declared column. -/
inductive TokenRole where
  | ordinary
  /-- A receiver and its last selector can come from different modules. -/
  | qualified (selector : Site) (root? : Option String)
  /-- The caller's module qualifier has no authority over this receiver. -/
  | receiver (selector : Site)
  /-- Private roots and their offsets in a spelling awaiting static substitution. -/
  | composed (holes : Frame.LocalMarks)
  /-- A place selected by a checked operand or an explicit template input. -/
  | forwarded
  /-- A resident coordinate and its field selection have already been read. -/
  | savedIndex
  | copiedRange (steps : List RangeStep)
  /-- Each index of a packed path can come from a different input. -/
  | indexed (indices : List Frame.IndexSite)
  | spelling (name : String)
  /-- A projected alias keeps its own use site and the selector's lexical origin. -/
  | fieldAlias (name : String) (site : Site) (nominal? : Option String)
  | column (ref : ColumnName)
  /-- A lexical constructor. A static conversion keeps its bound scalar type. -/
  | constructor (type? : Option String := none)
  /-- A scalar's bit constructor keeps the type resolved at its use site. -/
  | fromBits (name : String)
  /-- A built-in operation chosen before procedure lookup. -/
  | intrinsic
  /-- A qualified input slot carries the path used in the caller's source. -/
  | groupInput (path : String)
  /-- Retain the issuing family when a signature splices another signature. -/
  | issuedInput (definition : String × Nat)
  /-- A whole contract retains its typed splices and declared nominal names. -/
  | signatureInput (index : Nat)
  | signatureType (name : String)
  /-- A type visible at a dotted endpoint. A local value still takes precedence. -/
  | endpoint (owner : String)
  /-- A word-valued property of a type selected at specialization. -/
  | typeQuery (owner : String)
  /-- A qualified sum constructor. The token text names the resolved sum. -/
  | sumTag (source : String)
  /-- A typed zero already assigned to one role by range expansion. -/
  | initializer
  /-- A static integer keeps its resolved type when read as an expression. -/
  | integer (type : String)
  /-- A contextual word retains its syntax until a reader selects a place.
      A formal belongs to its worker's frame across static copies. -/
  | privateWord (name : String) (formal : Option Frame.WorkerRead := none)
  /-- A computed place keeps the site of its selection. -/
  | rowPlace (cell : Site)
  /-- A quoted callee selects a lexical declaration. A template may bind it to a type. -/
  | declared (name : String) (nominal : Bool)
  /-- Implicit punctuation for a whitespace-separated operand group. -/
  | operandDelimiter
  /-- A loop enclosure keeps its binding index independently of its authored site. -/
  | iteration (row : Nat)
  /-- Field labels have the scope of this opening. The token still selects the type. -/
  | opening (site : Site)
  deriving Inhabited, Repr, DecidableEq

/-- Both `..` and the shorthand `place row.x` can select a role by name. -/
@[inline] def roleMarker (text : String) := text == ".." || text == "place"

def TokenRole.recordRange (role : TokenRole) (step : RangeStep) : TokenRole :=
  let earlier := match role with | .copiedRange steps => steps | _ => []
  .copiedRange (step::earlier)

structure Token extends Site where
  text : String
  role : TokenRole := .ordinary
  /-- Width of the authored spelling before substitution. -/
  width : Nat := text.length
  /-- Exclusive end when the spelling crosses a physical line. -/
  continuation? : Option (Nat × Nat) := none
  /-- A substituted operand cannot supply a surrounding keyword or delimiter. -/
  lexical : Bool := true
  deriving Inhabited, Repr

@[inline] def Token.isDelimiter (t : Token) := t.role matches .operandDelimiter

/-- A resolved column cannot denote a local place. -/
@[inline] def Token.isColumn (t : Token) := t.role matches .column _

@[inline] def Token.isReceiver (t : Token) := t.role matches .receiver _
@[inline] def Token.isIntrinsic (t : Token) := t.role matches .intrinsic
@[inline] def Token.isConstructor (t : Token) := t.role matches .constructor _ | .integer _ | .fromBits _ | .declared _ true

def Site.token (s : Site) (text : String) : Token := {s with text}

def Site.delimiter (s : Site) (text : String) : Token := {s with text,role := .operandDelimiter}

def Site.forwarded (s : Site) (text : String) : Token := {s with text, role := .forwarded}

/-- Keep one identifier at the operand site. The column retains the full family path. -/
def ColumnName.token (col : ColumnName) (site : Site) : Token :=
  let name := SourceSlots.spelling (Identifier.short col.family)
  {site.token ("`" ++ name ++ "`") with role := .column col}

/-- Exclusive end of a single-line spelling, in Unicode scalars. -/
def Token.endColumn (t : Token) := t.column + t.width

/-- A minus belongs to a signed list cell only when it touches the digits. -/
@[inline] def Token.signsNumber (sign number : Token) : Bool :=
  sign.text == "-" && sign.line == number.line && sign.endColumn == number.column && number.text.front.isDigit

/-- Read the exclusive end in lexer coordinates without allocating a
    position for each test of an ordinary inter-token gap. -/
@[inline] def Token.atEnd (t : Token) (read : Nat → Nat → α) : α :=
  match t.continuation? with
  | some p => read p.1 p.2
  | none => read t.line t.endColumn

/-- An inserted delimiter takes the next token's position. -/
abbrev Token.insertedBefore (mark next : Token) :=
  mark.line == next.line && mark.column == next.column

/-- One rewritten word spans its first and last authored spellings. -/
def Token.widthThrough (t last : Token) := last.endColumn - t.column

/-- Keep the first token's diagnostic site and the last token's boundary.
    Group projections and arithmetic placeholders can span physical lines. -/
def Token.through (t last : Token) : Token :=
  let stop := last.atEnd Prod.mk
  let same := t.line == stop.1
  {t with width := if same then stop.2 - t.column else t.width
          continuation? := if same then none else some stop}

/-- Authored spelling after call qualification or place projection. -/
@[inline] def Token.constructorName (t : Token) : Option String :=
  match t.role with
  | .spelling name | .fieldAlias name .. | .sumTag name | .declared name _ => some name
  | _ => none

def Token.tagName (t : Token) := t.constructorName.getD t.text

@[inline] def Token.fieldOrigin (t : Token) : Site × Option String :=
  match t.role with
  | .fieldAlias _ site nominal? => (site,nominal?)
  | .signatureType name => (t.toSite,some name)
  | _ => (t.toSite,none)

def Token.fieldAlias (t field : Token) : Token :=
  let origin := field.fieldOrigin
  {t with text := field.text,role := .fieldAlias t.tagName origin.1 origin.2}

/-- A static row may complete the spelling after a private root. -/
def Token.privateSpelling? (t : Token) (name : String) : Option String :=
  if Identifier.privateName name then
    match t.role with
    | .spelling key | .fieldAlias key .. | .declared key _ =>
      if name.back == '>' && key.back != '>' then some (key ++ name.dropWhile (· != '<')) else some key
    | .qualified _ (some key) =>
      let root := if key.front == '`' then Identifier.inside key else key
      some (root ++ name.dropWhile fun c => c != '.' && c != '<')
    | .composed [(0,m)] => m.spelling?.map (· ++ name.drop m.width)
    | _ => none
  else none

/-- Read a type, catalog member or named argument at its authored site.
    A place with the same name keeps its private identity. -/
@[inline] def Token.operandName (t : Token) : Token :=
  if t.role matches .ordinary then t else
  match t.privateSpelling? t.text with
  | some key => {t with text := key, role := .ordinary}
  | none => t

/-- A qualified input and an imported callable can share a spelling.
    Recover the authored path when the parser selects a call. -/
def Token.callee (t : Token) : Token :=
  match t.role with
  | .groupInput path => {t with text := path, role := .ordinary}
  | _ => t

def Token.isBase10 (t : Token) :=
  t.text.front.isDigit && (number.prefix? t.text).isNone

def Token.isDecimal (t : Token) :=
  t.isBase10 && (t.text.contains '.' || t.text.contains 'e' || t.text.contains 'E')

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.sourceLine}:{site.sourceColumn}: {code}: {message}"

private def keywords : Std.HashSet String := .ofList ["module","import","pub","domain","resource","type","record","interface",
      "impl","const","view","edit","take","using","return","if","else","while","for","parallel","in","match",
      "scope","break","continue","unsafe","spawn","await","true","false"]

def reserved (name : String) := keywords.contains name

def validName (name : String) : Bool := Identifier.valid name && !reserved name

/-- Spell a resolved source identifier in an expression. -/
def spellName (name : String) : String :=
  if validName name then name else "`" ++ name ++ "`"

/-- Receiver selections follow the member. An indexed suffix already
    starts there and a dotted call keeps its original root location. -/
def Token.selectorSite (t : Token) :=
  match t.role with
  | .qualified site _ | .receiver site => site
  | _ => t.toSite

def callName (root : Token) (fields : Array Token) : Token :=
  if fields.isEmpty then root else
    let spelling := match root.role with
      | .composed _ => root.privateSpelling? (root.text.takeWhile (· != '<'))
      | _ => root.constructorName
    let lexical := root.lexical && fields.all (·.lexical)
    let token := if lexical then root else root.through fields.back!
    {token with text := String.intercalate "." (root.text :: fields.toList.map (·.text)),
                lexical, role := .qualified fields.back!.toSite spelling}

end Vive.Surface
