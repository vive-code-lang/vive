-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Core.WordLiteral
import Vive.Surface.Frame.Codes
import Vive.Surface.Frame.Scalar
import Vive.Surface.Lexer.Decimal

namespace Vive.Surface.Frame.CodeColumns
open Source (Line Declaration)

/-- The optional leading sign of a tight ratio belongs to the whole value. -/
def floatingBits? (p : IEEE.Precision) (raw : String) :=
  decimalOr? p raw fun neg magnitude ts => do
    let #[a,slash,b,_] := ts | none
    guard (a.isBase10 && b.isBase10 && slash.text == "/" && a.text ++ "/" ++ b.text == magnitude)
    let n ← number.value? a.text
    let d ← number.value? b.text
    guard (0 < d)
    return IEEE.pack p neg n d 0

/-- Resolve a tagged cell in the importing file's scope. The empty mask
    retains its family until this point so even an empty column checks visibility. -/
def resolveNumber (codes : Codes) (raw : String) : Except String Nat := do
  if raw.front.isDigit then
    if let some value := number.value? raw then return value
  if let some key := CodeLabel.joined? raw then
    let some group := codes.group? key.family | throw s!"unknown code '{raw}'"
    if key.read == .count then return group.members.size
    return ← group.value key.family key.member (key.read == .mask)
  if raw.endsWith "::[]" then
    let family := Source.labelPath (raw.dropRight 4)
    unless (codes.group? family).isSome do throw s!"unknown code family '{family}'"
    return 0
  match integerMember? raw with
  | some (.ofNat n) => return n
  | some (.negSucc _) => throw s!"'{raw}' is negative in an unsigned column"
  | none => throw s!"expected a code, integer literal or integer-valued scalar member, got '{raw}'"

def checkWidth (width : Core.IR.WordWidth) (raw : String) (value : Nat) : Except String Unit := do
  unless value >>> width.bits == 0 do throw s!"'{raw}' does not fit u{width.bits}"

def cellValue (codes : Codes) (col : Column) (raw : String) : Except String String := do
  if let .floating p := col.encoding then
    let some bits := floatingBits? p raw |
      throw s!"expected a decimal {p.spelling} literal or an integer ratio with a positive denominator, got '{raw}'"
    return toString bits.toNat
  let .unsigned width := col.encoding | foldBytes raw Core.ByteLiterals.appendHexByte ""
  if Core.ByteLiterals.packed raw then
    return toString (← Core.WordTable.byteEntry width raw).toNat
  let value ← resolveNumber codes raw
  checkWidth width raw value
  return toString value

def cell (codes : Codes) (site : Line) (col : Column) (raw : String) : Except String String :=
  (cellValue codes col raw).tryCatch fun msg => invalidCodeRow site s!"column '{col.field}': {msg}"

/-- A misplaced label survives completion as an extra cell. -/
def arityError (name : String) (count : Nat) (cells : List String) : String :=
  match cells.find? (·.endsWith ":") with
  | some label => s!"unexpected cell label '{label}': supply a value for a defaulted column in declaration order"
  | none => s!"'{name}' needs {count} column values"

/-- An imported source header can precede elaboration of its own columns.
    A compiled header stores exact values, including hex-encoded byte cells. -/
def readAttributes (attrs : CodeGroup.Attributes) : Except String Declaration :=
  attrs.prepare attrs.declaration

/-- Select the dense row before qualifying its fields. Repeated static
    reads pay for the selected row and its schema. -/
def readRow (attrs : CodeGroup.Attributes) (table : String) (index : Nat) : Except String Declaration := do
  let d := attrs.declaration
  let some row := d.body[index+1]? | throw s!"missing row in '{table}'"
  attrs.prepare {d with body := #[d.body[0]!,row]}

/-- Read an unsigned cell as digits for a static expression or array count. -/
def unsignedCell (codes : Codes) (group : CodeGroup) (table : String) (index : Nat) : Except String String := do
  let some attrs := group.attributes | throw s!"missing column '{table}'"
  let d ← readRow attrs table index
  let row := d.body[1]!
  let fields ← group.columns.get.val
  let some (col@⟨_,_,.unsigned _⟩,j) := findColumn? fields table
    | throw s!"expected an unsigned code column, got '{table}'"
  let some raw := row.words[j+1]? | throw s!"missing cell in '{table}'"
  cell (attrs.scope codes) row col raw

/-- Preserve the exact payload of a supplier-bound column in a default. -/
def operandCell (codes : Codes) (group : CodeGroup) (table : String) (index : Nat) : Except String String := do
  let some attrs := group.attributes | throw s!"missing column '{table}'"
  let d ← readRow attrs table index
  let row := d.body[1]!
  let fields ← group.columns.get.val
  let some (col,j) := findColumn? fields table | throw s!"missing column '{table}'"
  let some raw := row.words[j+1]? | throw s!"missing cell in '{table}'"
  let data ← match attrs with
    | .compiled _ => pure raw
    | .source .. => cell (attrs.scope codes) row col raw
  return match col.encoding with
    | .unsigned _ => "word(" ++ data ++ ")"
    | .floating p => p.spelling ++ ".from_bits(" ++ data ++ ")"
    | .bytes => byteToken data

/-- Materialize the selected rows of one byte column as a literal. -/
def columnToken (group : CodeGroup) (attrs : CodeGroup.Attributes) (d : Declaration) (name label : String) : Except String String := do
  let fields ← group.columns.get.val
  let some (col@⟨_,_,.bytes⟩,j) := findColumn? fields name
    | throw s!"expected a bytes column '{label}'"
  let hex ← d.body.foldlM (fun hex row => do
    return hex ++ (← byteValue attrs col j row)) "" (start := 1)
  return byteToken hex

def joinedColumn (codes : Codes) (label : String) : Except String String := do
  let some (family,field) := Identifier.qualified label | throw "expected ..Family.column in a byte cell"
  let some group := codes.group? (Source.labelPath family) | throw s!"unknown code family '{family}'"
  let some attrs := group.attributes | throw s!"expected a bytes column '{label}'"
  let d ← readAttributes attrs
  columnToken group attrs d (d.header.words[1]! ++ "." ++ field) label

/-- Use the ordinary qualified cell reader to resolve a named piece.
    A quoted piece and the current member spelling pass through. -/
def projectedPiece (codes : Codes) (token : String) : Except String String := do
  if token.startsWith ".." && token != ".." then return ← joinedColumn codes (token.drop 2)
  if Core.ByteLiterals.quoted token then return token
  let some key := CodeLabel.joined? token codes | return token
  let .column col := key.read | return token
  let table := col.qualified
  let some group := codes.group? key.family | throw s!"unknown code family '{key.family}'"
  let index ← group.value key.family key.member
  let some attrs := group.attributes | throw s!"missing column '{table}'"
  columnToken group attrs (← readRow attrs table index) table token

/-- Read the cells in schema order after checking the row width.
    A static tuple starts with its member name. -/
@[inline] def readCells (columns : List α) (items : List String) (initial : Array String)
    (read : α → String → Except String String) :=
  Analysis.Indexed.foldPairsM columns items initial fun values _ col raw => do
    return values.push (← read col raw)

def bindings (codes : Codes) (group : CodeGroup) (arity : Nat) : Except String (Array (Array String)) := do
  let some attrs := group.attributes | do
    unless arity == 2 do throw "expected a member or (member, value)"
    return group.members.map fun (name,value) => #[name,toString value]
  let codes := attrs.scope codes
  let d ← readAttributes attrs
  let fields ← group.columns.get.val
  unless arity == fields.size + 1 do
    throw s!"bind the member name and {fields.size} columns of '{d.header.words[1]!}'"
  let cols := fields.toList
  group.members.mapIdxM fun i (name,_) => do
    let row := d.body[i+1]!
    let inputs := row.words.tail
    unless inputs.length == fields.size do invalidCodeRow row (arityError name fields.size inputs)
    readCells cols inputs ((Array.mkEmpty arity).push name) fun col raw => do
      match attrs,col.encoding with
      | .compiled _,.bytes => pure (byteToken raw)
      | .source .., .bytes => do
        if raw.front == '(' then return byteToken (← cell codes row col raw)
        return raw
      | .compiled _,_ => pure raw
      | .source .., _ => cell codes row col raw

end Vive.Surface.Frame.CodeColumns
