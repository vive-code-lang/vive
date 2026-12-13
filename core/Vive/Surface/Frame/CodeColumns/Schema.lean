-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Line
import Vive.Source.TypeGroups
import Vive.Source.Word
import Vive.Surface.Frame.Tables
import Vive.Surface.Frame.Codes.Data

namespace Vive.Surface.Frame.CodeColumns
open Source (Line)

inductive Encoding where
  | bytes
  | unsigned (width : Core.IR.WordWidth)
  | floating (precision : IEEE.Precision)
  deriving Inhabited

structure Column where
  /-- The linked numeric table or byte pool. -/
  name : String
  /-- The column label in the authored schema. -/
  field : String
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
  | _ =>
    match Core.IR.WordWidth.ofName? ty with
    | some w => .ok (.unsigned w)
    | none => site.problem s!"unknown column type '{ty}'; expected u8, u16, u32, u64, word, f32, f64 or bytes"

def familyRole (name : String) : String × Bool :=
  if name.endsWith ".mask" then (name.dropRight 5,true) else (name,false)

/-- A family supplies unsigned column values without changing their storage type. -/
def storage (ty : String) : String × Option (String × Bool) :=
  match ty.splitOn "<" with
  | [width,tail] =>
    let width := Core.IR.WordWidth.storageName width
    let role := familyRole (tail.dropRight 1)
    if width.startsWith "u" && tail.endsWith ">" && Codes.familyName role.1 then
      (width,some role)
    else (ty,none)
  | _ => (Core.IR.WordWidth.storageName ty,none)

def Column.read (family : String) (site : Line) (field : String) : Except String Column := do
  let [name,ty] := field.splitOn ":" | site.problem "expected a named code column"
  unless Identifier.valid name do site.problem s!"invalid column name '{name}'"
  if ty == "" then site.problem s!"missing type for code column '{name}'"
  let encoding ← Column.parseEncoding site (storage ty).1
  return ⟨family ++ "." ++ name,name,encoding⟩

def constants : List String → List (String × Option String)
  | [] => []
  | field :: "=" :: value :: rest => (field,some value) :: constants rest
  | field :: rest =>
    let name := field.takeWhile (· != '=')
    let value := if name == field then none else some (field.drop (name.length + 1))
    (name,value) :: constants rest

/-- The next type on the schema row applies to each untyped name
    before it. Initializers belong to their own names. -/
def typedField (entry : String × Option String) (suffix : String) :=
  let (name,value) := entry
  let typed := if name.contains ':' then name else name ++ suffix
  value.elim typed (fun v => typed ++ "=" ++ v)

def typedFields (fields : List (String × Option String)) :=
  Source.groupTypes Prod.fst typedField fields ":"

def annotate (body : Array Line) : Array Line :=
  match body[0]?.map (·.words) with
  | some ("columns" :: fields) =>
    let keys := constants fields
    if keys.any (·.1.contains ':') && keys.any (!·.1.contains ':') then
      body.modify 0 fun row => {row with content := .text ("columns" :: typedFields keys)}
    else body
  | _ => body

def readColumns (family : String) (site : Line) (fields : List String) : Except String (Array Column) := do
  let mut cols := #[]
  for field in fields do
    cols := cols.push (← Column.read family site field)
  unless Vive.allDistinct (cols.toList.map Column.name) do site.problem "duplicate code column"
  return cols

def byteIndex? (fields : Array Column) (name : String) :=
  fields.findIdx? fun col => col.name == name && (col.encoding matches .bytes)

def Column.numericTable? (c : Column) : Option (String × TableKind) :=
  c.width.map fun _ =>
    (c.name, match c.encoding with | .floating p => .floating p | _ => .word)

end Vive.Surface.Frame.CodeColumns
