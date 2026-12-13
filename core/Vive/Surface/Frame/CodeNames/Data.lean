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

/-- The qualified field is both the worker name and the column cache key. -/
def Codes.indexedTable? (codes : Codes) (known : String → Option TableKind)
    (root : Token) (field? : Option String) : Except String (Option TableRead) := do
  let some field := field? |
    return (known root.text).map fun kind => {target := root,kind}
  let bound := if root.isColumn then codes.provider? root.text else none
  let some group := bound <|> codes.groupAt? root | do
    let target := {root with text := (ColumnName.mk root.text field).qualified}
    let some kind := known target.text | return none
    if kind matches .bytes _ then return none
    return some {target,kind}
  let col : ColumnName := ⟨group.family,field⟩
  let key := col.qualified
  let target := {root with text := key}
  if let some kind := known key then return some {target,kind}
  let some kind ← group.columnKind? target.text | throw s!"unknown column '{field}' in code family '{root.text}'"
  return some {target,kind,cache? := some key}

/-- A template can use tables generated with its body, then those in
    its defining file. Substituted operands retain their own module. -/
def Callables.indexedTable? (s : Callables) (codes : Codes) (known : String → Option TableKind)
    (root : Token) (field? : Option String) (place : Bool) : Except String (Option TableRead) := do
  let scope? := s.scopeAt? root.toSite
  if root.isColumn || (field?.isSome && scope?.any (·.codes.contains root.text)) then
    let some read ← codes.indexedTable? known root field? | return none
    let id := read.target.text
    if s.tables.privateOrigins.contains id then
      return some {read with target := {read.target with text := Source.Targets.bound id}}
    return some read
  if let some scope := scope? then
    let name := field?.elim root.text (fun field => root.text ++ "." ++ field)
    if let some id := scope.tables[name]? then
      if let some kind := s.tables.workers[id]? then
        return some {target := {root with text := Source.Targets.bound id},kind := kind.mapOffsets Source.Targets.bound}
    if !place && (known name).isSome then throw s!"'{name}' is not in the template's defining scope"
    return none
  if place then return none
  codes.indexedTable? known root field?

end Vive.Surface.Frame
