-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Delimited
import Vive.Source.Syntax
import Vive.Source.TypeGroups
import Vive.Source.Word
import Vive.Surface.Frame.Tables
import Vive.Surface.Token
import Vive.Identifier

namespace Vive.Surface.Frame

def invalidCodeRow (row : Source.Line) (reason : String) : Except String α :=
  failAt (row.file.getD "<source>") (Site.atPosition row.number row.column) "S_SYNTAX" reason

namespace CodeColumns
open Source (Line Declaration)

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

def findColumn? (fields : Array Column) (name : String) : Option (Column × Nat) :=
  (fields.findIdx? (·.name == name)).map fun j => (fields[j]!,j)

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
    | none => invalidCodeRow site s!"unknown column type '{ty}'; expected u8, u16, u32, u64, word, f32, f64 or bytes"

def familyRole (name : String) : String × Bool :=
  if name.endsWith ".mask" then (name.dropRight 5,true) else (name,false)

/-- A family supplies unsigned column values without changing their storage type. -/
def storage (ty : String) : String × Option (String × Bool) :=
  match Text.splitField? ty '<' with
  | some (width,some tail) =>
    let width := Core.IR.WordWidth.storageName width
    let raw := familyRole (tail.dropRight 1)
    let role := (Source.labelPath raw.1,raw.2)
    if width.startsWith "u" && tail.endsWith ">" && Identifier.validPath role.1 true then
      (width,some role)
    else (ty,none)
  | _ => (Core.IR.WordWidth.storageName ty,none)

@[inline] def namedField (site : Line) (field : String) : Except String (String × String) :=
  match Source.slotField? field with
  | some (name,some ty) => .ok (name,ty)
  | _ => invalidCodeRow site "expected a named code column"

def Column.read (family : String) (site : Line) (field : String)
    (stored : String → String := fun ty => (storage ty).1) : Except String Column := do
  let (name,ty) ← namedField site field
  unless Identifier.valid name do invalidCodeRow site s!"invalid column name '{name}'"
  if ty == "" then invalidCodeRow site s!"missing type for code column '{name}'"
  let encoding ← Column.parseEncoding site (stored ty)
  return ⟨family ++ "." ++ name,name,encoding⟩

def constants (fields : List String) : List (String × Option String) :=
  go [] fields
where
  go (out : List (String × Option String)) : List String → List (String × Option String)
    | [] => out.reverse
    | field :: "=" :: value :: rest => go ((field,some value) :: out) rest
    | field :: rest =>
      let entry := (Text.splitFirst? field '=').elim (field,none) fun (name,value) => (name,some value)
      go (entry :: out) rest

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

def readColumns (family : String) (site : Line) (fields : List String)
    (stored : String → String := fun ty => (storage ty).1) : Except String (Array Column) := do
  let cols ← fields.mapM (Column.read family site · stored)
  unless Vive.allDistinct (cols.map Column.name) do invalidCodeRow site "duplicate code column"
  return cols.toArray

/-- A family with attributes has one name per row. Collect names before
    resolving attribute values so references follow normal import visibility. -/
def schema? (d : Source.Declaration) : Option (List String) := do
  guard (d.header.words.head? == some "codes")
  let "columns" :: fields := (← d.body[0]?).words | none
  guard (fields.any (·.contains ':'))
  return fields

def columns (d : Declaration) (locate : Line → Line) : Except String (Array Column) := do
  let some fields := schema? d | return #[]
  readColumns d.header.words[1]! (locate d.body[0]!) fields

def byteIndex? (fields : Array Column) (name : String) :=
  fields.findIdx? fun col => col.name == name && (col.encoding matches .bytes)

def Column.numericKind? (c : Column) : Option TableKind :=
  match c.encoding with
  | .bytes => none
  | .unsigned _ => some .word
  | .floating p => some (.floating p)

end CodeColumns
end Vive.Surface.Frame
