-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes
import Vive.Surface.Frame.Scalar
import Vive.Surface.Lexer.Decimal

namespace Vive.Surface.Frame.CodeColumns
open Source (Line Declaration)

/-- Read a tight ratio of whole base-ten numbers in a floating data cell.
    The optional leading sign belongs to the whole value. -/
def ratio? (raw : String) : Option (Nat × Nat) := do
  let magnitude := if raw.startsWith "-" then raw.drop 1 else raw
  let .ok #[a,slash,b,_] := lex "" magnitude 1 | none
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
    let family := Source.labelPath (raw.dropRight 4)
    unless (codes.group? family).isSome do throw s!"unknown code family '{family}'"
    return 0
  match integerConstant? raw with
  | some (.ofNat n) => return n
  | some (.negSucc _) => throw s!"'{raw}' is negative in an unsigned column"
  | none => throw s!"expected a code, integer literal or integer-valued scalar member, got '{raw}'"

def cell (codes : Codes) (site : Line) (col : Column) (raw : String) : Except String String := do
  let atRow := fun msg => site.location ++ ": column '" ++ col.field ++ "': " ++ msg
  if let .floating p := col.encoding then
    let some bits := floatingBits? p raw |
      throw (atRow s!"expected a decimal {p.spelling} literal or an integer ratio with a positive denominator, got '{raw}'")
    return toString bits.toNat
  let .unsigned width := col.encoding | do
    let data ← (readBytes raw).mapError atRow
    -- A compiled header carries exact bytes, independent of the host's string escapes.
    return data.foldl Core.ByteLiterals.appendHexByte ""
  let value ← (resolveNumber codes raw).mapError atRow
  unless value < 2^width.bits do throw (atRow s!"'{raw}' does not fit u{width.bits}")
  return toString value

/-- Header byte columns contain two hex digits per byte. Reconstruct one
    literal token so zero, quotes and arbitrary bytes survive substitution. -/
def byteToken (hex : String) : String :=
  let (s,_) := hex.foldl (fun (s,first) c =>
    ((if first then s ++ "\\x" else s).push c,!first)) ("b\"",true)
  s.push '"'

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
  let some (⟨field,token,.unsigned width⟩,j) := fields.find? (·.1.name == table)
    | throw s!"expected an unsigned code column, got '{table}'"
  let some raw := row.words[j+1]? | throw s!"missing cell in '{table}'"
  cell (attrs.scope codes) row ⟨field,token,.unsigned width⟩ raw

/-- Read the same hex bytes from the checked source cell and the archived header. -/
def byteValue (attrs : CodeGroup.Attributes) (col : Column) (j : Nat) (row : Line) :
    Except String String := do
  let some raw := row.words[j+1]? | row.problem s!"missing column '{col.name}'"
  match attrs with
  | .compiled _ => pure raw
  | .source .. => cell {} row col raw

/-- Materialize the selected rows of one byte column as a literal. -/
def columnToken (group : CodeGroup) (attrs : CodeGroup.Attributes) (d : Declaration) (name label : String) : Except String String := do
  let fields ← group.columns.get.val
  let some (⟨table,field,.bytes⟩,j) := fields.find? (·.1.name == name)
    | throw s!"expected a bytes column '{label}'"
  let parts ← (d.body.extract 1 d.body.size).mapM (byteValue attrs ⟨table,field,.bytes⟩ j)
  return byteToken (String.join parts.toList)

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

end Vive.Surface.Frame.CodeColumns
