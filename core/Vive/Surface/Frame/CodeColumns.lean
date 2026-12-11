-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import Vive.Surface.Lexer
import Vive.Surface.Frame.Codes
import Vive.Surface.Frame.Tables
import Vive.Core.ByteLiterals.Decode
import Vive.IEEE.Decimal
import Vive.Source.Word

namespace Vive.Surface.Frame.CodeColumns
open Source (Line Declaration)

def vocabulary (d : Declaration) : Declaration :=
  if (schema? d).isNone then d else
  {d with body := (d.body.extract 1 d.body.size).map fun row =>
    {row with content := .text (row.words.take 1)}}

def declare (codes : Codes) (d : Declaration) (names : Std.HashMap String String := {}) : Except String (Codes × CodeGroup) :=
  codes.declare (vocabulary d) ((schema? d).map fun _ => .source (Thunk.pure d) names)

def addHeader (codes : Codes) (d : Declaration) : Except String Codes := do
  if (schema? d).isNone then return ← codes.add d
  return (← codes.declare (vocabulary d) (some (.compiled d))).1

inductive Encoding where
  | bytes
  | unsigned (width : Core.IR.WordWidth)
  | floating (precision : IEEE.Precision)
  deriving Inhabited

structure Column where
  name : String
  encoding : Encoding
  deriving Inhabited

def Column.width (col : Column) : Option Core.IR.WordWidth :=
  match col.encoding with
  | .bytes => none
  | .unsigned w => some w
  | .floating .binary32 => some .u32
  | .floating .binary64 => some .u64

def Column.parseEncoding (site : Line) (ty : String) : Except String Encoding :=
  match ty with
  | "bytes" => pure .bytes
  | "f32" => pure (.floating .binary32)
  | "f64" => pure (.floating .binary64)
  | _ => do
    let some bits := ty.dropPrefix? "u" | site.problem "expected an unsigned width, f32, f64 or bytes"
    let w ← (Core.IR.WordWidth.parseBits bits.toString).mapError (site.location ++ ": " ++ ·)
    pure (.unsigned w)

def familyRole (name : String) : String × Bool :=
  if name.endsWith ".mask" then (name.dropRight 5,true) else (name,false)

/-- A family supplies unsigned column values without changing their storage type. -/
def storage (ty : String) : String × Option (String × Bool) :=
  match ty.splitOn "<" with
  | [width,tail] =>
    let role := familyRole (tail.dropRight 1)
    if width.startsWith "u" && tail.endsWith ">" && Identifier.valid role.1 then
      (width,some role)
    else (ty,none)
  | _ => (ty,none)

def Column.read (family : String) (site : Line) (field : String) : Except String Column := do
  let [name,ty] := field.splitOn ":" | site.problem "expected a named code column"
  unless Identifier.valid name do site.problem s!"invalid column name '{name}'"
  if ty == "" then site.problem s!"missing type for code column '{name}'"
  let encoding ← Column.parseEncoding site (storage ty).1
  return ⟨family ++ "_" ++ name,encoding⟩

/-- Braced column arguments arrive as one spelling. Separate the label
    without disturbing a qualified code such as Family::Member. -/
def splitCell (source : String) : List String :=
  let name := source.takeWhile (· != ':')
  if name == source || !Identifier.valid name then [source] else
  let value := source.drop (name.length + 1)
  if value.isEmpty || value.startsWith ":" then [source]
  else [name ++ ":", value]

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

def constants : List String → List (String × Option String)
  | [] => []
  | field :: "=" :: value :: rest => (field,some value) :: constants rest
  | field :: rest =>
    let name := field.takeWhile (· != '=')
    let value := if name == field then none else some (field.drop (name.length + 1))
    (name,value) :: constants rest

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
  unless fields.any (·.contains '<') do return d
  let site := locate d.body[0]!
  let pairs ← fields.mapM fun field => do
    let [name,ty] := field.splitOn ":" | site.problem "expected a named code column"
    let (width,family) := storage ty
    return (name ++ ":" ++ width, family)
  let (names, scopes) := pairs.unzip
  let families := scopes.toArray
  let mut body := #[{d.body[0]! with content := .text ("columns" :: names)}]
  for row in d.body.extract 1 d.body.size do
    let name :: cells := row.words | (locate row).problem "missing code name"
    let values ← cells.zipIdx.mapM fun (raw,i) => do
      let some (family,mask) := families[i]?.join | return raw
      if mask && raw == "0" then return family ++ "::[]"
      unless Identifier.valid raw do (locate row).problem s!"expected a member of '{family}', got '{raw}'"
      let key := family ++ "::" ++ raw
      return if mask then key ++ ".mask" else key
    body := body.push {row with content := .text (name :: values)}
  return {d with body}

def readColumns (family : String) (site : Line) (fields : List String) : Except String (Array Column) := do
  let mut cols := #[]
  for field in fields do
    cols := cols.push (← Column.read family site field)
  unless Vive.allDistinct (cols.toList.map Column.name) do site.problem "duplicate code column"
  return cols

def columns (d : Declaration) (locate : Line → Line) : Except String (Array Column) := do
  let some fields := schema? d | return #[]
  readColumns d.header.words[1]! (locate d.body[0]!) fields

def byteIndex? (fields : Array Column) (name : String) :=
  fields.findIdx? fun col => col.name == name && (col.encoding matches .bytes)

def Column.numericTable? (c : Column) : Option (String × TableKind) :=
  c.width.map fun _ =>
    (c.name, match c.encoding with | .floating p => .floating p | _ => .word)

def tables (d : Declaration) (locate : Line → Line := id) : Except String (List (String × TableKind)) := do
  return (← columns d locate).toList.filterMap Column.numericTable?

def header (group : CodeGroup) (d : Declaration) (locate : Line → Line) : Except String Declaration := do
  if (schema? d).isNone then return group.header d
  for h : i in [:group.members.size] do
    unless group.members[i].2 == i do
      (locate d.body[i+1]!).problem "code columns use dense row numbers. Put a sparse wire code in a column"
  return d

/-- Lex the complete cell before rounding at the declared precision.
    Normalized headers and the indexed table carry the same bit word. -/
def decimalBits? (p : IEEE.Precision) (raw : String) : Option (IEEE.Raw p) := do
  let negative := raw.startsWith "-"
  let magnitude := if negative then raw.drop 1 else raw
  let .ok #[t,_] := lexFrame "" magnitude 1 | none
  guard (t.text == magnitude && t.isBase10)
  let bits := IEEE.ofDecimal p magnitude
  return if negative then IEEE.negate p bits else bits

/-- Read a tight ratio of whole base-ten numbers in a floating data cell.
    The optional leading sign belongs to the whole value. -/
def ratio? (raw : String) : Option (Nat × Nat) := do
  let magnitude := if raw.startsWith "-" then raw.drop 1 else raw
  let .ok #[a,slash,b,_] := lexFrame "" magnitude 1 | none
  guard (a.isBase10 && b.isBase10 && slash.text == "/" && a.text ++ "/" ++ b.text == magnitude)
  let n ← (a.text.replace "_" "").toNat?
  let d ← (b.text.replace "_" "").toNat?
  guard (0 < d)
  return (n,d)

def floatingBits? (p : IEEE.Precision) (raw : String) : Option (IEEE.Raw p) :=
  if let some bits := decimalBits? p raw then some bits
  else (ratio? raw).map fun (n,d) => IEEE.pack p (raw.startsWith "-") n d 0

/-- Resolve a tagged cell in the importing file's scope. The empty mask
    retains its family until this point so even an empty column checks visibility. -/
def resolveNumber (codes : Codes) (raw : String) : Except String Nat := do
  if let some key := CodeLabel.joined? raw then
    let some group := codes.group? key.family | throw s!"unknown code '{raw}'"
    return ← group.value key.family key.member (key.read == .mask)
  if raw.endsWith "::[]" then
    let family := raw.dropRight 4
    unless (codes.group? family).isSome do throw s!"unknown code family '{family}'"
    return 0
  let some n ← Core.wordLiteral? raw | throw "expected a code or word literal"
  return n.toNat

def cell (codes : Codes) (site : Line) (col : Column) (raw : String) : Except String String := do
  let atRow := fun msg => site.location ++ ": " ++ col.name ++ ": " ++ msg
  if let .floating p := col.encoding then
    let some bits := floatingBits? p raw |
      throw (atRow s!"expected a decimal {p.spelling} literal or an integer ratio with a positive denominator, got '{raw}'")
    return toString bits.toNat
  let .unsigned width := col.encoding | do
    let data ← (readBytes raw).mapError atRow
    -- A compiled header carries exact bytes, independent of the host's string escapes.
    return data.foldl (fun out b => out ++ b.toBitVec.toHex) ""
  let value ← (resolveNumber codes raw).mapError atRow
  unless value < 2^width.bits do throw (atRow s!"'{raw}' does not fit u{width.bits}")
  return toString value

/-- Header byte columns contain two hex digits per byte. Reconstruct one
    literal token so zero, quotes and arbitrary bytes survive substitution. -/
def byteToken (hex : String) : String :=
  let (s,_) := hex.foldl (fun (s,first) c =>
    ((if first then s ++ "\\x" else s).push c,!first)) ("\"",true)
  s.push '"'

/-- A misplaced label survives completion as an extra cell. -/
private def arityError (name : String) (count : Nat) (cells : List String) : String :=
  match cells.find? (·.endsWith ":") with
  | some label => s!"unexpected cell label '{label}': supply a value for a defaulted column in declaration order"
  | none => s!"'{name}' needs {count} column values"

private def prepare (attrs : CodeGroup.Attributes) (d : Declaration) : Except String Declaration :=
  match attrs with
  | .source .. => qualify d id
  | .compiled _ => pure d

/-- An imported source header can precede elaboration of its own columns.
    A compiled header stores exact values, including hex-encoded byte cells. -/
def readAttributes (attrs : CodeGroup.Attributes) : Except String Declaration :=
  prepare attrs attrs.declaration

/-- Select the dense row before qualifying its fields. Repeated static
    reads pay for the selected row and its schema. -/
def readRow (attrs : CodeGroup.Attributes) (table : String) (index : Nat) : Except String Declaration := do
  let d := attrs.declaration
  let some row := d.body[index+1]? | throw s!"missing row in '{table}'"
  prepare attrs {d with body := #[d.body[0]!,row]}

/-- Read the same hex bytes from the checked source cell and the archived header. -/
def byteValue (attrs : CodeGroup.Attributes) (col : Column) (j : Nat) (row : Line) :
    Except String String := do
  let some raw := row.words[j+1]? | row.problem s!"missing column '{col.name}'"
  match attrs with
  | .compiled _ => pure raw
  | .source .. => cell {} row col raw

/-- Materialize the selected rows of one byte column as a literal. -/
def columnToken (attrs : CodeGroup.Attributes) (d : Declaration) (name label : String) : Except String String := do
  let fields ← columns d id
  let some j := byteIndex? fields name | throw s!"expected a bytes column '{label}'"
  let parts ← (d.body.extract 1 d.body.size).mapM (byteValue attrs fields[j]! j)
  return byteToken (String.join parts.toList)

def joinedColumn (codes : Codes) (label : String) : Except String String := do
  let [family,field] := label.splitOn "." | throw "expected ..Family.column in a byte cell"
  let some group := codes.group? family | throw s!"unknown code family '{family}'"
  let some attrs := group.attributes | throw s!"expected a bytes column '{label}'"
  let d ← readAttributes attrs
  columnToken attrs d (d.header.words[1]! ++ "_" ++ field) label

/-- Use the ordinary qualified cell reader to resolve a named piece.
    A quoted piece and the current member spelling pass through. -/
def projectedPiece (codes : Codes) (token : String) : Except String String := do
  if token.startsWith ".." && token != ".." then return ← joinedColumn codes (token.drop 2)
  if token.front == '"' then return token
  let some key := CodeLabel.joined? token codes | return token
  let .column table := key.read | return token
  let some group := codes.group? key.family | throw s!"unknown code family '{key.family}'"
  let index ← group.value key.family key.member
  let some attrs := group.attributes | throw s!"missing column '{table}'"
  columnToken attrs (← readRow attrs table index) table token

def bindings (codes : Codes) (group : CodeGroup) (arity : Nat) : Except String (Array (Array String)) := do
  let some attrs := group.attributes | do
    unless arity == 2 do throw "expected a member or (member, value)"
    return group.members.map fun (name,value) => #[name,toString value]
  let codes := attrs.scope codes
  let d ← readAttributes attrs
  let fields ← columns d id
  unless arity == fields.size + 1 do
    throw s!"bind the member name and {fields.size} columns of '{d.header.words[1]!}'"
  group.members.zipIdx.mapM fun ((name,_),i) => do
    let row := d.body[i+1]!
    let cells := row.words.tail.toArray
    unless cells.size == fields.size do row.problem (arityError name fields.size cells.toList)
    let values ← (fields.zip cells).mapM fun (col,raw) =>
      match attrs,col.encoding with
      | .compiled _,.bytes => pure (byteToken raw)
      | .source .., .bytes => do
        if raw.front == '(' then return byteToken (← cell codes row col raw)
        return raw
      | .compiled _,_ => pure raw
      | .source .., _ => cell codes row col raw
    return #[name] ++ values

abbrev Tables := Array (Array Line)

structure Row where
  values : Array String
  tables : Tables

structure Matrix where
  rows : Array Line
  tables : Tables

def Row.append (codes : Codes) (fields : Array Column) (source site : Line) (row : Row)
    (item : String × Nat) : Except String Row := do
  let (raw,j) := item
  let col := fields[j]!
  let v ← cell codes site col raw
  let tables := if col.width.isSome then row.tables.modify j (·.push {source with content := .text [v]})
    else row.tables
  return ⟨row.values.push v,tables⟩

def Matrix.append (codes : Codes) (fields : Array Column) (locate : Line → Line) (m : Matrix)
    (source : Line) : Except String Matrix := do
  let site := locate source
  let key :: items := source.words | site.problem "missing code name"
  let name := (key.splitOn "=").head!
  unless items.length == fields.size do site.problem (arityError name fields.size items)
  let row ← items.zipIdx.foldlM (Row.append codes fields source site) ⟨#[name],m.tables⟩
  return ⟨m.rows.push {source with content := .text row.values.toList},row.tables⟩

def Column.table (column : Column) (site : Line) (values : Array Line) : Option Declaration :=
  column.width.map fun width =>
    let header := {site with content := .text ["table",column.name,s!"u{width.bits}"]}
    {header,body := values}

def Matrix.declarations (m : Matrix) (d : Declaration) (fields : Array Column) : Array Declaration :=
  (fields.zip m.tables).foldl (fun result (column,values) =>
    match column.table d.header values with
    | none => result
    | some table => result.push table) #[{d with body := m.rows}]

/-- Numeric attributes use ordinary indexed tables. Keep the resolved columns
    in the exported vocabulary so a header-only consumer sees the same rows. -/
def elaborate (codes : Codes) (d : Declaration) (locate : Line → Line) : Except String (Array Declaration) := do
  let fields ← columns d locate
  if fields.isEmpty then return #[d]
  let init : Matrix := ⟨#[d.body[0]!],Array.replicate fields.size #[]⟩
  let result ← d.body.foldlM (Matrix.append codes fields locate) init (start := 1)
  return result.declarations d fields

end Vive.Surface.Frame.CodeColumns
