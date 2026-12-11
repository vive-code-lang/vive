-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.CodeNames.Pool
import Vive.Surface.Syntax.Tree

/-! Resolve an indexed table or byte column for framed emission and
    the independent source reader. -/
namespace Vive.Surface.Frame

private def bytePool (rows : Array Source.Line) (cell : Source.Line → Except String String) :
    Except String BytePool := do
  let mut hex := ""
  let mut offsets := #[0]
  for i in [1:rows.size] do
    let bytes ← cell rows[i]!
    hex := hex ++ bytes
    offsets := offsets.push (hex.utf8ByteSize / 2)
  let layout := BytePool.layoutFor offsets.back!
  return ⟨rows.size-1,layout,BytePool.words offsets layout.bytes,CodeColumns.byteToken hex⟩

/-- The first row is the schema. Source and archived rows supply the same hex
    bytes for a literal read and for the shared runtime pool. -/
private def byteColumn (attrs : CodeGroup.Attributes) (col : CodeColumns.Column) (j : Nat) : ByteColumn :=
  let rows := attrs.declaration.body
  let cell := CodeColumns.byteValue attrs col j
  let literal? (index : String) := do
    let i ← index.toNat?
    let row ← rows[i+1]?
    let hex ← (cell row).toOption
    return (CodeColumns.byteToken hex, hex.utf8ByteSize / 2)
  ⟨literal?, Thunk.mk fun _ => bytePool rows cell⟩

private def CodeGroup.columnKind? (group : CodeGroup) (name : String) : Except String (Option TableKind) := do
  let some attrs := group.attributes | return none
  let fields ← CodeColumns.columns attrs.declaration id
  let some j := fields.findIdx? (·.name == name) | return none
  let field := fields[j]!
  if let some (_,kind) := field.numericTable? then return some kind
  return some (.bytes (byteColumn attrs field j))

/-- Bare table names can have several underscore splits. Numeric tables
    take precedence. For bytes there must be a unique owning family. -/
def Codes.column? (codes : Codes) (name : String) : Except String (Option TableKind) := do
  let mut family := ""
  let mut byteColumns := []
  for c in name.toList do
    if c == '_' then
      if let some group := codes.group? family then
        match ← group.columnKind? name with
        | some (.bytes col) => byteColumns := col :: byteColumns
        | some kind => return some kind
        | none => pure ()
    family := family.push c
  match byteColumns with
  | [] => return none
  | [col] => return some (.bytes col)
  | _ => throw s!"ambiguous byte column '{name}'. Write Family.column[index]"

def tableBase? : Expr → Option (Token × Option String)
  | .name t =>
    if let .column col := t.role then some ({t with text := col.family},some col.field)
    else some (t,none)
  | .field (.name t) field => some (t,some field.text)
  | _ => none

structure TableRead where
  target : Token
  kind : TableKind
  cache? : Option String := none

def TableRead.valueType (item : TableRead) : String :=
  match item.kind with
  | .bytes _ => "bytes"
  | .floating p => p.spelling
  | .word | .rows _ => "word"

/-- An indexed byte column lends an immutable view of the selected row. -/
@[inline] def readsByteColumn {m} [Monad m] (lookup : Expr → m (Option TableRead)) (e : Expr) : m Bool := do
  let .index base .. := e | return false
  return (← lookup base).any fun item => item.kind matches .bytes _

/-- Qualifiers select exactly one vocabulary. Keep that spelling in the
    column cache even when two owners produce the same underscored name. -/
def Codes.indexedTable? (codes : Codes) (known : String → Option TableKind)
    (root : Token) (field? : Option String) : Except String (Option TableRead) := do
  let some field := field? | do
    if let some kind := known root.text then return some {target := root, kind}
    let some kind ← codes.column? root.text | return none
    return some {target := root, kind, cache? := some root.text}
  let some group := codes.group? root.text | do
    -- Positional tables export each column as a numeric worker.
    let target := {root with text := root.text ++ "_" ++ field}
    let some kind := known target.text | do
      if let some reason := codes.ambiguity? root.text then throw reason
      return none
    if kind matches .bytes _ then return none
    return some {target,kind}
  let col : ColumnName := ⟨group.family,field⟩
  let key := col.qualified
  let target := {root with text := col.table}
  if let some kind := known key then return some {target,kind}
  let some kind ← group.columnKind? target.text | throw s!"unknown column '{field}' in code family '{root.text}'"
  return some {target,kind,cache? := some key}

/-- Use the same table and column names in type-argument lookahead as in indexed reads. -/
def Codes.isTable (codes : Codes) (tables : Tables) (root : Token) (field : Option String) :=
  (codes.indexedTable? (fun key => tables[key]?) root field).toOption.join.isSome

end Vive.Surface.Frame
