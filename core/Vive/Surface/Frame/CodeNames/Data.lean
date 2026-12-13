-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Pool
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.CallScope.Index

/-! Resolve an indexed table or byte column for framed emission and
    the independent source reader. -/
namespace Vive.Surface.Frame

private def CodeGroup.columnKind? (group : CodeGroup) (name : String) : Except String (Option TableKind) := do
  let some attrs := group.attributes | return none
  let fields ← CodeColumns.columns attrs.declaration id
  let some j := fields.findIdx? (·.name == name) | return none
  let field := fields[j]!
  if let some (_,kind) := field.numericTable? then return some kind
  return some (.bytes (ByteColumn.read attrs field j))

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
  | .field base field => (catalogName? base).map (·,some field.text)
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
  let bound := if root.isColumn then codes.provider? root.text else none
  let some group := bound <|> codes.group? root.text | do
    -- Positional tables export each column as a numeric worker.
    let qualified := root.text ++ "." ++ field
    let target := {root with text := if (known qualified).isSome then qualified else root.text ++ "_" ++ field}
    let some kind := known target.text | return none
    if kind matches .bytes _ then return none
    return some {target,kind}
  let col : ColumnName := ⟨group.family,field⟩
  let key := col.qualified
  let target := {root with text := col.table}
  if let some kind := known key then return some {target,kind}
  let some kind ← group.columnKind? target.text | throw s!"unknown column '{field}' in code family '{root.text}'"
  return some {target,kind,cache? := some key}

/-- A template can use tables generated with its body, then those in
    its defining file. Substituted operands retain their own module. -/
def Callables.indexedTable? (s : Callables) (codes : Codes) (known : String → Option TableKind)
    (root : Token) (field? : Option String) (place : Bool) : Except String (Option TableRead) := do
  if !root.isColumn then
    if let some file := s.module? root.toSite then
      if let some line := s.tables.sites[root.text]? then
        if s.module? (.atPosition line 1) == some file then return ← codes.indexedTable? known root field?
      if let some scope := s.definitions[file]? then
        if field?.isSome && scope.codes.contains root.text then
          return ← (codes.inOwner scope.codes).indexedTable? known root field?
        let name := field?.elim root.text (fun field => root.text ++ "." ++ field)
        if let some id := scope.tables[name]? then
          if let some kind := s.tables.workers[id]? then
            return some {target := {root with text := Source.Targets.bound id},kind := kind.mapOffsets Source.Targets.bound}
        if !place && (known name).isSome then throw s!"'{name}' is not in the template's defining scope"
        return none
    if place then return none
  codes.indexedTable? known root field?

/-- Use the same table and column names in type-argument lookahead as in indexed reads. -/
def Codes.isTable (codes : Codes) (tables : Tables) (root : Token) (field : Option String) :=
  (codes.indexedTable? (fun key => tables[key]?) root field).toOption.join.isSome

end Vive.Surface.Frame
