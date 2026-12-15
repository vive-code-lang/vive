-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic

namespace Vive.Source

abbrev Symbols := Std.HashMap String String
abbrev Protocols := Std.HashMap String (List String)

/-- Prefer the shortest visible spelling, breaking ties lexicographically. -/
def preferredSpelling (name : String) : Option String → String
  | none => name
  | some prior =>
    if name.length < prior.length || (name.length == prior.length && name < prior) then name else prior

def preferredNames (bindings : Symbols) : Symbols :=
  bindings.fold (init := {}) fun names label key => names.insert key (preferredSpelling label names[key]?)

/-- Fold over the separators in a qualified member name. -/
@[inline] def foldPrefixes (name : String) (separator : Char) (init : α)
    (add : String.Pos → α → α) : α :=
  (name.foldl (fun (p,acc) c => (p + c, if c == separator then add p acc else acc)) (0,init)).2

abbrev ColumnGroups := Std.HashMap String (Array (String × String))

/-- Suffixes retain the leading dot so selection changes only the
    authored prefix. Keep the order of the provider's table map. -/
def groupColumns (names : Symbols) : ColumnGroups := names.fold (init := {}) fun groups path id =>
  foldPrefixes path '.' groups fun p acc => acc.alter (path.extract 0 p) fun xs =>
    some ((xs.getD #[]).push (path.extract p path.endPos,id))

/-- Index a table map on first selection. Replacing the map also
    replaces its index, including when reading an archived interface. -/
def TableColumns (names : Symbols) :=
  { index : Thunk ColumnGroups // index.get = groupColumns names }

instance (names : Symbols) : Inhabited (TableColumns names) :=
  ⟨⟨Thunk.mk fun _ => groupColumns names, rfl⟩⟩

structure FileExports where
  procedures : Symbols := {}
  nominals : Symbols := {}
  templates : Symbols := {}
  codes : Symbols := {}
  tables : Symbols := {}
  columns : TableColumns tables := default
  protocols : Protocols := {}
  /-- Canonical receiver ID → member → worker. Aliases preserve this map. -/
  inherent : Std.HashMap String Symbols := {}
  /-- Lexical bindings retained by a template's defining file. -/
  methods : Symbols := {}
  imports : Symbols := {}
  selections : Std.HashSet String := {}
  deriving Inhabited

abbrev ExportIndex := Std.HashMap String FileExports

end Vive.Source
