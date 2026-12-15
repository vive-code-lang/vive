-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Pool
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.CallScope.Index

/-! Resolve an indexed table or byte column for framed emission and
    the independent source reader. -/
namespace Vive.Surface.Frame

private def CodeGroup.columnKind? (group : CodeGroup) (name : String) : Except String (Option TableKind) := do
  let some attrs := group.attributes | return none
  let fields ← group.columns.get.val
  let some (field,j) := CodeColumns.findColumn? fields name | return none
  if let some kind := field.numericKind? then return some kind
  return some (.bytes (ByteColumn.read attrs field j))

def tableBase? : Expr → Option (Token × Option String)
  | .name t =>
    if let .column col := t.role then some ({t with text := col.family},some col.field)
    else some (t,none)
  | .field base field => (catalogName? base).map (·,some field.text)
  | _ => none

private def placeRoot? : Expr → Option Token
  | .name t => some t
  | .field base _ | .index base .. => placeRoot? base
  | _ => none

/-- Only a place visible at the selector's site can shadow a catalog.
    Use the place's private root before recovering the public spelling. -/
@[inline] def Callables.shadowsCatalog {m} [Monad m] (s : Callables)
    (lookup : String → m (Option String)) (base : Expr) : m Bool := do
  let some key := placeRoot? base | return false
  if key.isColumn then return false
  -- An expanded field alias already passed lookup at the written name.
  let fixed := (key.role matches .spelling _) && key.text.front == '#'
  unless fixed || s.placeVisible key do return false
  return (← lookup (key.text.takeWhile (· != '.'))).isSome

structure TableRead where
  target : Token
  kind : TableKind
  cache? : Option String := none

private def TableRead.bound (read : TableRead) (id : String) :=
  {read with target := {read.target with text := Source.Targets.bound id}}

def TableRead.valueType (item : TableRead) : String :=
  match item.kind with
  | .bytes _ => "bytes"
  | .floating p => p.spelling
  | .word | .rows _ => "word"

/-- An indexed byte column lends an immutable view of the selected row. -/
@[inline] def readsByteColumn {m} [Monad m] (lookup : Expr → m (Option TableRead)) (e : Expr) : m Bool := do
  let .index base .. := e | return false
  return (← lookup base).any fun item => item.kind matches .bytes _

/-- A code column carries its provider identity through a same-named local place. -/
def Codes.indexedTable? (codes : Codes) (known : String → Option TableKind)
    (root : Token) (field : String) : Except String (Option TableRead) := do
  let some group := codes.groupAt? root <|> codes.provider? root.text | return none
  let key := (ColumnName.mk group.family field).qualified
  let target := {root with text := key}
  -- A dotted key may name an imported scalar table. Cache the schema
  -- read separately under the resolved provider's explicit selection.
  let selected := group.family ++ "::" ++ field
  if let some kind := known selected then return some {target,kind}
  let some kind ← group.columnKind? key | throw s!"unknown column '{field}' in code family '{root.text}'"
  return some {target,kind,cache? := some selected}

@[inline] def TableScope.worker? (s : TableScope) (root : Token) (id : String) : Option TableRead := do
  let kind ← s.workers[id]?
  return {target := {root with text := Source.Targets.bound id},kind}

@[inline] def TableScope.field? (s : TableScope) (symbols : Option Source.Symbols)
    (root : Token) (field : String) : Option TableRead := do
  let owner ← symbols.bind (·[root.text]?)
  let id := (ColumnName.mk owner field).qualified
  s.worker? root id

/-- Resolve an explicit column in the scope that owns the selector.
    Archived templates and checked workers supply that scope separately. -/
def TableScope.readColumn (s : TableScope) (symbols : Option Source.Symbols) (codes : Codes)
    (known : String → Option TableKind) (root : Token) (field : String) : Except String TableRead := do
  if let some item := s.field? symbols root field then return item
  let schema := fun key => known key <|> s.workers[key]?
  let some read ← codes.indexedTable? schema root field | throw s!"unknown column '{root.text}::{field}'"
  return read.bound read.target.text

/-- A template can use tables generated with its body, then those in
    its defining file. Substituted operands retain their own module. -/
def Callables.indexedTable? (s : Callables) (codes : Codes) (known : String → Option TableKind)
    (root : Token) (field? : Option String) (place : Bool) : Except String (Option TableRead) := do
  if place && !root.isColumn then return none
  let definition := s.scopeAt? root.toSite
  let symbols := definition.map (·.tables) <|> s.fileScope.map (·.tables)
  if let some field := field? then
    if root.isColumn then return some (← s.tables.readColumn symbols codes known root field)
  let name := field?.elim root.text (fun field => root.text ++ "." ++ field)
  let key := symbols.bind (·[name]?)
  if let some id := key then
    if let some item := s.tables.worker? root id then
      return some {item with kind := item.kind.mapOffsets Source.Targets.bound}
  else if let some field := field? then
    if (s.tables.field? symbols root field).isSome || (codes.groupAt? root).any (fun g => (g.column? field).isSome) then
      throw s!"select the column with '{root.text}::{field}[index]'"
    return none
  let some kind := known name | return none
  if definition.isSome then throw s!"'{name}' is not in the template's defining scope"
  let read : TableRead := {target := {root with text := name},kind}
  return some (key.elim read read.bound)

end Vive.Surface.Frame
