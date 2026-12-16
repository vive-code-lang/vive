-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import Vive.Surface.Frame.CodeColumns.Schema
import Vive.Core.ByteLiterals.Decode

namespace Vive.Surface.Frame

/-- Hyphens and capitals at word boundaries separate the macro's words. -/
def Codes.macroName (name : String) : String :=
  go "VIVE_CODES_" '_' name.toList
where
  go (out : String) (prev : Char) : List Char → String
    | [] => out
    | c :: rest =>
      let begins := c.isUpper && (prev.isLower || prev.isDigit || (prev.isUpper && rest.head?.any Char.isLower))
      let out := if begins then out.push '_' else out
      go (out.push (if c == '-' then '_' else c.toUpper)) c rest

/-- Supply the conventional symbol before ordinary header checks and lookup expansion. -/
def Codes.namedMacro (words : List String) : List String :=
  match words with
  | "codes" :: name :: "c" :: suffix =>
    if suffix.isEmpty || suffix.head? == some "lookup" then
      "codes" :: name :: "c" :: Codes.macroName (Source.memberName name) :: suffix
    else words
  | _ => words

namespace CodeColumns
open Source (Line Declaration)

/-- A labeled cell can arrive as one spelling. Separate the label
    without disturbing a qualified code such as Family::Member. -/
def splitCell (source : String) : List String :=
  match Identifier.prefixEnd? source with
  | none => [source]
  | some i =>
    let next : String.Pos := ⟨i+1⟩
    if !source.atEnd next && source.get ⟨i⟩ == ':' && source.get next != ':' then
      [source.extract 0 next, source.extract next source.endPos]
    else [source]

/-- A column default or labeled override can precede a selector in
    the same word. Locate the catalog without splitting its name. -/
def operand? (word : String) : Option (Nat × String × String) := do
  let (head,key) ← Source.memberParts? word
  let family := (head.toSubstring.takeRightWhile fun c => c != '=' && c != ':').toString
  return (head.length - family.length,family,key)

/-- A required column consumes its positional cell. A defaulted column
    consumes a labeled override at that position or supplies its default. -/
structure CellInput where
  bytes : Bool
  fallback : Option (String × String)

def CellInput.read (column : String × Option String) : CellInput :=
  ⟨column.1.endsWith ":bytes",column.2.map fun v => (column.1.takeWhile (· != ':') ++ ":",v)⟩

/-- Identifiers in byte columns are literal spellings. Substitution and
    grouped-member expansion have already chosen the row's own name. -/
def CellInput.literal (col : CellInput) (raw : String) :=
  if col.bytes && Identifier.valid raw then "\"" ++ raw ++ "\"" else raw

def defaultValue (member raw : String) :=
  if raw == ".." then member.takeWhile (· != '=') else raw

/-- A labeled override drops its key. A missing override prepends the default. -/
@[inline] def CellInput.fill (col : CellInput) (member : String) (width : Nat) (cells : List String) :=
  match if width > 0 then none else col.fallback with
  | none => cells
  | some (label, raw) =>
    if cells.head? == some label && !cells.tail.isEmpty then cells.tail
    else defaultValue member raw :: cells

/-- Consume the positional prefix, then use required cells, labels and defaults. -/
def interleave (member : String) (width : Nat) : List CellInput → List String → List String := go [] width
where
  go (out : List String) (width : Nat) : List CellInput → List String → List String
    | [], cells => out.reverseAux cells
    | col :: rest, cells =>
      match col.fill member width cells with
      | [] => out.reverse
      | v :: tail => go (col.literal v :: out) (width - 1) rest tail

/-- A leading parenthesized name list shares its cells. Each member
    keeps the authored row's site for the ordinary name and cell checks. -/
def groupedRow (row : Line) : List Line :=
  match row.words with
  | "(" :: rest =>
    let (names,after) := rest.span (· != ")")
    if names.isEmpty || after.isEmpty then [row]
    else names.map fun name => {row with content := .text (name :: after.tail)}
  | _ => [row]

def expandMembers (body : Array Line) : Array Line :=
  match body[0]?.map (·.words) with
  | some ("columns" :: fields) =>
    if fields.any (·.contains ':') && body.any (fun row => row.words.head? == some "(") then
      body.foldl (fun out row => out ++ groupedRow row) (Array.mkEmpty body.size)
    else body
  | _ => body

/-- Capture a parenthesized list of byte fragments as one column cell.
    The member list has already expanded, so each .. names its own row. -/
def groupParts (member : String) : Option String → List String → List String := go []
where
  go (out : List String) : Option String → List String → List String
    | pending, [] => out.reverseAux pending.toList
    | none, x :: xs =>
      if x == "(" then go out (some x) xs else go (x :: out) none xs
    | some front, x :: xs =>
      if x == ")" then go ((front ++ x) :: out) none xs
      else
        let piece := if x == ".." then "\"" ++ member ++ "\"" else x
        go out (some (front ++ " " ++ piece)) xs

def groupInput (textual : Bool) (name : String) (cells : List String) : List String :=
  if textual && cells.contains "(" then groupParts (name.takeWhile (· != '=')) none cells else cells

@[specialize] def appendPart (emit : α → UInt8 → α) (acc : α) (token : String) : Except String α :=
  (Core.ByteLiterals.fold token emit acc).mapError fun why => s!"byte fragment '{token}': {why}"

/-- A cell contains one literal or a group of complete literals. Append
    their bytes directly to a lookup key or an encoded header cell. -/
@[specialize] def foldBytes (raw : String) (emit : α → UInt8 → α) (acc : α) : Except String α :=
  if raw.front != '(' then Core.ByteLiterals.fold raw emit acc else
  if raw.back != ')' then .error "unterminated byte cell" else
  match Source.tokens ((raw.drop 1).dropRight 1) with
  | [] => .error "empty byte cell"
  | pieces => pieces.foldlM (appendPart emit) acc

def readBytes (raw : String) : Except String (Array UInt8) := foldBytes raw Array.push #[]

/-- Prepare raw source cells before qualification, lookup and projection.
    Compiled declarations already contain canonical byte encodings. -/
def completeCells (body : Array Line) : Array Line :=
  match body[0]?.map (·.words) with
  | some ("columns" :: fields) =>
    if fields.any (fun field => field.contains '=' || field.endsWith ":bytes") && fields.any (·.contains ':') then
      let parsed := constants fields
      let schema := parsed.map Prod.fst
      let inputs := parsed.map CellInput.read
      let count := inputs.length
      let throughRequired := count - (inputs.reverse.takeWhile (·.fallback.isSome)).length
      let textual := inputs.any (·.bytes)
      body.mapIdx fun i row =>
        if i == 0 then {row with content := .text ("columns" :: schema)}
        else match row.words with
          | name :: cells =>
            let cells := (groupInput textual name cells).flatMap splitCell
            let width := cells.findIdx (·.endsWith ":")
            let positional := if throughRequired <= width then width else 0
            let values := interleave name positional inputs cells
            {row with content := .text (name :: values)}
          | [] => row
    else body
  | _ => body

def complete (body : Array Line) : Array Line := completeCells (expandMembers body)

/-- Expand a family annotation before collecting headers. The ordinary cell
    resolver still checks visibility, member names and the storage width. -/
def qualify (d : Declaration) (locate : Line → Line) : Except String Declaration := do
  let hdr := {d.header with content := .text (Codes.namedMacro d.header.words)}
  let d := {d with header := hdr, body := complete d.body}
  let some fields := schema? d | return d
  let named := fields.any (·.contains '<')
  unless named || fields.any (·.endsWith ":word") do return d
  let site := locate d.body[0]!
  let pairs ← fields.mapM (field site)
  let (names, scopes) := pairs.unzip
  let schema := {d.body[0]! with content := .text ("columns" :: names)}
  if !named then return {d with body := d.body.set! 0 schema}
  let families := scopes.toArray
  let body ← d.body.mapIdxM fun i row => do
    if i == 0 then return schema
    let name :: cells := row.words | invalidCodeRow (locate row) "missing code name"
    let values ← cells.mapIdxM fun j raw => item locate row families[j]?.join raw
    return {row with content := .text (name :: values)}
  return {d with body}
where
  field (site : Line) (field : String) : Except String (String × Option (String × Bool)) := do
    let (name,ty) ← namedField site field
    let (width,family) := storage ty
    return (name ++ ":" ++ width, family)
  @[inline] item (locate : Line → Line) (row : Line) (role : Option (String × Bool)) (raw : String) : Except String String := do
    let some (family,mask) := role | return raw
    if mask && raw == "0" then return family ++ "::[]"
    unless Identifier.valid raw do invalidCodeRow (locate row) s!"expected a member of '{family}', got '{raw}'"
    let key := family ++ "::" ++ raw
    return if mask then key ++ ".mask" else key

def Column.table (column : Column) (site : Line) (exported : Bool) (width : Core.IR.WordWidth)
    (body : Array Line) (format : String → Source.TableType := .codeColumn) : Declaration :=
  let word := s!"u{width.bits}"
  let words := ["table",column.name,word]
  let header := {site with content := .text (if exported then words else "private" :: words)}
  let ty := match column.encoding with
    | .floating p => p.spelling
    | _ => word
  {header,body,tableType? := some (format ty)}

end CodeColumns

/-- Collected imports can expose cells before defaults and family
    annotations are resolved. Checked and generated rows are ready. -/
inductive CodeGroup.Attributes where
  | source (rows : Thunk Source.Declaration) (names : Std.HashMap String String) (pending : Bool)
  | compiled (rows : Source.Declaration)

def CodeGroup.Attributes.declaration : CodeGroup.Attributes → Source.Declaration
  | .source d _ _ => d.get
  | .compiled d => d

def CodeGroup.Attributes.prepare (attrs : CodeGroup.Attributes) (d : Source.Declaration) : Except String Source.Declaration :=
  match attrs with
  | .source _ _ true => CodeColumns.qualify d id
  | _ => pure d

end Vive.Surface.Frame
