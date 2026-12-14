-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import Vive.Surface.Frame.CodeColumns.Schema
import Vive.Core.ByteLiterals.Decode

namespace Vive.Surface.Frame

/-- Split before capitals at word boundaries, including the end of an acronym. -/
def Codes.macroName (name : String) : String := Id.run do
  let chars := name.toList.toArray
  let mut symbol := "VIVE_CODES_"
  let mut prev := '_'
  for h : i in [:chars.size] do
    let c := chars[i]
    if c.isUpper && (prev.isLower || prev.isDigit || (prev.isUpper && chars[i+1]?.any Char.isLower)) then
      symbol := symbol.push '_'
    symbol := symbol.push c.toUpper
    prev := c
  return symbol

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

def vocabulary (d : Declaration) : Declaration :=
  if (schema? d).isNone then d else
  {d with body := (d.body.extract 1 d.body.size).map fun row =>
    {row with content := .text (row.words.take 1)}}

/-- Braced column arguments arrive as one spelling. Separate the label
    without disturbing a qualified code such as Family::Member. -/
def splitCell (source : String) : List String :=
  let name := source.takeWhile (· != ':')
  if name == source || !Identifier.valid name then [source] else
  let value := source.drop (name.length + 1)
  if value.isEmpty || value.startsWith ":" then [source]
  else [name ++ ":", value]

/-- A column default or labeled override can precede a selector in
    the same word. Locate the catalog without splitting its name. -/
def operand? (word : String) : Option (Nat × String × String) := do
  guard (word.contains ':')
  let [head,key] := word.splitOn "::" | none
  let family := (head.toSubstring.takeRightWhile fun c => c != '=' && c != ':').toString
  return (head.length - family.length,family,key)

/-- A required column consumes its positional cell. A defaulted column
    consumes a labeled override at that position or supplies its default. -/
structure CellInput where
  bytes : Bool
  fallback : Option (String × String)

/-- Most fields end in a width digit. Compare the last character before
    walking back through the rest of a type suffix. -/
@[inline] def hasType (field ty : String) :=
  let suffix := ":" ++ ty
  field.back == suffix.back && field.endsWith suffix

def CellInput.read (column : String × Option String) : CellInput :=
  ⟨hasType column.1 "bytes",column.2.map fun v => (column.1.takeWhile (· != ':') ++ ":",v)⟩

/-- Identifiers in byte columns are literal spellings. Substitution and
    grouped-member expansion have already chosen the row's own name. -/
def CellInput.literal (col : CellInput) (raw : String) :=
  if col.bytes && Identifier.valid raw then "\"" ++ raw ++ "\"" else raw

def defaultValue (member raw : String) :=
  if raw == ".." then member.takeWhile (· != '=') else raw

/-- Consume the positional prefix, then use required cells, labels and defaults. -/
def interleave (member : String) (width : Nat) : List CellInput → List String → List String
  | [], cells => cells
  | col :: rest, cells =>
    let use := fun x tail => col.literal x :: interleave member (width - 1) rest tail
    match if width > 0 then none else col.fallback with
    | some (label, raw) =>
      let fallback := defaultValue member raw
      match cells with
      | key :: value :: more => if key == label then use value more else use fallback cells
      | _ => use fallback cells
    | none => match cells with
      | x :: cells => use x cells
      | [] => []

/-- A leading parenthesized name list shares its cells. Each member
    keeps the authored row's site for the ordinary name and cell checks. -/
def groupedRow (row : Line) : List Line :=
  match row.words with
  | "(" :: rest =>
    let stop := rest.findIdx (· == ")")
    if stop == 0 || stop == rest.length then [row]
    else
      let cells := rest.drop (stop+1)
      (rest.take stop).map fun name => {row with content := .text (name :: cells)}
  | _ => [row]

def expandMembers (body : Array Line) : Array Line :=
  match body[0]?.map (·.words) with
  | some ("columns" :: fields) =>
    if fields.any (·.contains ':') && body.any (fun row => row.words.head? == some "(") then
      (body.toList.flatMap groupedRow).toArray
    else body
  | _ => body

/-- Capture a parenthesized list of byte fragments as one column cell.
    The member list has already expanded, so each .. names its own row. -/
def groupParts (member : String) : Option String → List String → List String
  | none, [] => []
  | some front, [] => [front]
  | none, x :: xs =>
    if x == "(" then groupParts member (some x) xs
    else x :: groupParts member none xs
  | some front, x :: xs =>
    if x == ")" then (front ++ x) :: groupParts member none xs
    else
      let piece := if x == ".." then "\"" ++ member ++ "\"" else x
      groupParts member (some (front ++ " " ++ piece)) xs

def groupInput (textual : Bool) (name : String) (cells : List String) : List String :=
  if textual && cells.contains "(" then groupParts (name.takeWhile (· != '=')) none cells else cells

def appendPart (parts : Array UInt8) (token : String) : Except String (Array UInt8) := do
  let data ← (Core.ByteLiterals.decode token).mapError fun why => s!"byte fragment '{token}': {why}"
  return parts ++ data

/-- A byte cell is one literal or a group of independently decoded literals.
    Source and compiled lookup keys share the resulting bytes. -/
def readBytes (raw : String) : Except String (Array UInt8) := do
  unless raw.front == '(' do return ← Core.ByteLiterals.decode raw
  unless raw.back == ')' do throw "unterminated byte cell"
  let pieces := Source.tokens ((raw.drop 1).dropRight 1)
  if pieces.isEmpty then throw "empty byte cell"
  pieces.foldlM appendPart #[]

/-- Prepare raw source cells before qualification, lookup and projection.
    Compiled declarations already contain canonical byte encodings. -/
def completeCells (body : Array Line) : Array Line :=
  match body[0]?.map (·.words) with
  | some ("columns" :: fields) =>
    if fields.any (fun field => field.contains '=' || hasType field "bytes") && fields.any (·.contains ':') then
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
  unless named || fields.any (hasType · "word") do return d
  let site := locate d.body[0]!
  let pairs ← fields.mapM fun field => do
    let [name,ty] := field.splitOn ":" | invalidCodeRow site "expected a named code column"
    let (width,family) := storage ty
    return (name ++ ":" ++ width, family)
  let (names, scopes) := pairs.unzip
  let schema := {d.body[0]! with content := .text ("columns" :: names)}
  if !named then return {d with body := d.body.set! 0 schema}
  let families := scopes.toArray
  let mut body := #[schema]
  for row in d.body.extract 1 d.body.size do
    let name :: cells := row.words | invalidCodeRow (locate row) "missing code name"
    let values ← cells.zipIdx.mapM fun (raw,i) => do
      let some (family,mask) := families[i]?.join | return raw
      if mask && raw == "0" then return family ++ "::[]"
      unless Identifier.valid raw do invalidCodeRow (locate row) s!"expected a member of '{family}', got '{raw}'"
      let key := family ++ "::" ++ raw
      return if mask then key ++ ".mask" else key
    body := body.push {row with content := .text (name :: values)}
  return {d with body}

def tables (d : Declaration) (locate : Line → Line := id) : Except String (List (String × TableKind)) := do
  return (← columns d locate).toList.filterMap Column.numericTable?

def Column.table (column : Column) (site : Line) (exported : Bool) (values : Array Line) (flat := false) : Option Declaration :=
  column.width.map fun width =>
    let words := ["table",column.name,s!"u{width.bits}"]
    let header := {site with content := .text (if exported then words else "private" :: words)}
    let ty := match column.encoding with
      | .floating p => p.spelling
      | _ => s!"u{width.bits}"
    {header,body := values,tableType? := some (if flat then .cell ty else .column ty)}

end CodeColumns
end Vive.Surface.Frame
