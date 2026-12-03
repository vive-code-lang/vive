-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Codes
import Vive.Core.ByteLiterals
import Vive.Source.Word

namespace Vive.Surface.Frame.CodeColumns
open Source (Line Declaration)

/-- A family with attributes has one name per row. Collect names before
    resolving attribute values so references follow normal import visibility. -/
private def schema? (d : Declaration) : Option (List String) := do
  guard (d.header.words.head? == some "codes")
  let "columns" :: fields := (← d.body[0]?).words | none
  guard (fields.any (·.contains ':'))
  return fields

def vocabulary (d : Declaration) : Declaration :=
  if (schema? d).isNone then d else
  {d with body := (d.body.extract 1 d.body.size).map fun row =>
    {row with content := .text (row.words.take 1)}}

structure Column where
  name : String
  width : Option Core.IR.WordWidth
  deriving Inhabited

private def columns (d : Declaration) (locate : Line → Line) : Except String (Array Column) := do
  let some fields := schema? d | return #[]
  let site := locate d.body[0]!
  let mut result := #[]
  for field in fields do
    let [name,ty] := field.splitOn ":" | site.problem "expected a named code column"
    unless Identifier.valid name do site.problem s!"invalid column name '{name}'"
    let width ← if ty == "bytes" then pure none else do
      let some bits := ty.dropPrefix? "u" | site.problem "expected an unsigned width or bytes"
      let width ← (Core.IR.WordWidth.parseBits bits.toString).mapError (site.location ++ ": " ++ ·)
      pure (some width)
    result := result.push (⟨d.header.words[1]! ++ "_" ++ name,width⟩ : Column)
  unless Vive.allDistinct (result.toList.map Column.name) do site.problem "duplicate code column"
  return result

def tables (d : Declaration) (locate : Line → Line := id) : Except String (List String) := do
  return (← columns d locate).toList.filterMap fun c => c.width.map fun _ => c.name

def header (group : CodeGroup) (d : Declaration) (locate : Line → Line) : Except String Declaration := do
  if (schema? d).isNone then return group.header d
  for h : i in [:group.members.size] do
    unless group.members[i].2 == i do
      (locate d.body[i+1]!).problem "code columns use dense row numbers. Put a sparse wire code in a column"
  return d

private def cell (codes : Codes) (site : Line) (col : Column) (raw : String) : Except String String := do
  let atRow := fun msg => site.location ++ ": " ++ col.name ++ ": " ++ msg
  let some width := col.width | do
    let data ← (Core.ByteLiterals.decode raw).mapError atRow
    -- A compiled header carries exact bytes, independent of the host's string escapes.
    return data.foldl (fun out b => out ++ b.toBitVec.toHex) ""
  let value ← if let some (family,member) := Codes.qualified? raw then do
    let group := codes.direct[family]? <|> codes.indirect.bind (· family)
    let some n := group.bind (·.byName[member]?) | throw (atRow s!"unknown code '{raw}'")
    pure n
  else do
    let some n ← (Core.wordLiteral? raw).mapError atRow | throw (atRow "expected a code or word literal")
    pure n.toNat
  unless value < 2^width.bits do throw (atRow s!"'{raw}' does not fit u{width.bits}")
  return toString value

/-- Numeric attributes use ordinary indexed tables. Keep the resolved columns
    in the exported vocabulary so a header-only consumer sees the same rows. -/
def elaborate (codes : Codes) (d : Declaration) (locate : Line → Line) : Except String (Array Declaration) := do
  let fields ← columns d locate
  if fields.isEmpty then return #[d]
  let mut rows := #[d.body[0]!]
  let mut tables : Array (Array Line) := Array.replicate fields.size #[]
  for row in d.body[1:] do
    let site := locate row
    let key :: items := row.words | site.problem "missing code name"
    let name := (key.splitOn "=").head!
    unless items.length == fields.size do site.problem s!"'{name}' needs {fields.size} column values"
    let mut values := #[name]
    for (raw,j) in items.zipIdx do
      let col := fields[j]!
      let v ← cell codes site col raw
      values := values.push v
      if col.width.isSome then
        tables := tables.modify j (·.push {row with content := .text [v]})
    rows := rows.push {row with content := .text values.toList}
  let mut declarations := #[{d with body := rows}]
  for (col,values) in fields.zip tables do
    if let some width := col.width then
      let header := {d.header with content := .text ["table",col.name,s!"u{width.bits}"]}
      declarations := declarations.push {header,body := values}
  return declarations

end Vive.Surface.Frame.CodeColumns
