-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic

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

structure FileExports where
  procedures : Symbols := {}
  nominals : Symbols := {}
  templates : Symbols := {}
  codes : Symbols := {}
  tables : Symbols := {}
  protocols : Protocols := {}
  /-- Canonical receiver ID → member → worker. Aliases preserve this map. -/
  inherent : Std.HashMap String Symbols := {}
  /-- Lexical bindings retained by a template's defining file. -/
  methods : Symbols := {}
  imports : Symbols := {}
  deriving Inhabited

abbrev ExportIndex := Std.HashMap String FileExports

end Vive.Source
