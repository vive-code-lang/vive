-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns
import Vive.Source.Comments

namespace Vive.Surface.Frame
open Source (Line)

/-- Keep the full spelling, including any code family. -/
abbrev ColumnTypes := Std.HashMap String {f : String // ∃ site col, CodeColumns.Column.read "" site f = .ok col}

namespace ColumnTypes

def starts (s : Substring) := (s.dropPrefix? "columns:".toSubstring).isSome

/-- Selection supplies only missing types. Each table chooses its own
    column order and constants. -/
def field (types : ColumnTypes) (entry : String × Option String) (suffix := ":") : String :=
  let (name,value) := entry
  let typed := if name.contains ':' then name else
    (types[name]?.map Subtype.val).getD (name ++ suffix)
  value.elim typed (fun v => typed ++ "=" ++ v)

/-- The next written type fills names without a lexical binding.
    Defaults stay with their own names and never supply a type. -/
def group (types : ColumnTypes) (fields : List (String × Option String)) : List String :=
  (fields.foldr (fun entry (suffix,rest) =>
    let next := if entry.1.contains ':' then entry.1.dropWhile (· != ':') else suffix
    (next,types.field entry suffix :: rest)) (":",[])).2

def read (site : Line) : Except String ColumnTypes := do
  let "columns:" :: fields := site.words | site.problem "expected columns: NAME:TYPE ..."
  let mut types : ColumnTypes := {}
  let fields := if fields.all (·.contains ':') then fields else group {} (fields.map (·,none))
  for field in fields do
    match h : CodeColumns.Column.read "" site field with
    | .error msg => throw msg
    | .ok col =>
      let name := field.takeWhile (· != ':')
      if types.contains name then site.problem s!"duplicate code column '{name}'"
      types := types.insert name ⟨field,site,col,h⟩
  return types

def words (types : ColumnTypes) (xs : List String) : List String :=
  match xs with
  | "columns" :: fields =>
    if types.isEmpty && !fields.any (·.contains ':') then xs
    else "columns" :: types.group (CodeColumns.constants fields)
  | _ => xs

def annotate (types : ColumnTypes) (body : Array Line) : Array Line :=
  if types.isEmpty && !(body[0]?.any fun row =>
      row.words.head? == some "columns" && (CodeColumns.constants row.words.tail).any (!·.1.contains ':')) then body else
  body.modify 0 fun row => {row with content := .text (types.words row.words)}

/-- Physical lookups precede header collection. Build their lexical scope
    once per file, on demand for the first abbreviated schema. -/
def index (lines : Array String) : Thunk (Std.HashMap Nat ColumnTypes) :=
  Thunk.mk fun _ => Id.run do
    let hidden := Source.Comments.hidden (String.intercalate "\n" lines.toList)
    let mut types : ColumnTypes := {}
    let mut sites : Std.HashMap Nat ColumnTypes := {}
    let mut region := Source.Rows.Section.declarations
    for i in [:lines.size] do
      let row := lines[i]!.toSubstring
      if hidden.contains (i+1) then continue
      let (next,header) := region.advance row
      region := next
      if !header then continue
      if starts row then
        types := (read ⟨i+1,Source.lineTokens row,none,1⟩).toOption.getD {}
      else if !types.isEmpty && Source.RowHead.begins row ["codes"] then sites := sites.insert i types
    return sites

def preceding (lines : Array String) (pos : Nat) (sites := index lines) : ColumnTypes :=
  sites.get.getD pos {}

def capture (types : Thunk ColumnTypes) (body : Array Line) : Array Line :=
  match body[0]?.map (·.words) with
  | some ("columns" :: fields) =>
    if (CodeColumns.constants fields).any (!·.1.contains ':') then types.get.annotate body else body
  | _ => body

end ColumnTypes
end Vive.Surface.Frame
