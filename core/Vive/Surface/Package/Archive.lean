-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Lean.Data.Json.FromToJson

namespace Vive.Surface.Package
open Lean

def jsonPairs (j : Json) : Result (List (String × Json)) := do
  return (← j.getObj?).fold (fun xs k v => (k,v) :: xs) []

private def readMap (decode : Json → Result α) (j : Json) : Result (Std.HashMap String α) := do
  (← jsonPairs j).foldlM (fun table (n,v) => do return table.insert n (← decode v)) {}

private def readNames [FromJson α] (j : Json) (key : String) : Result (Std.HashMap String α) := do
  readMap fromJson? (← j.getObjVal? key)

private def nameObject [ToJson α] (names : Std.HashMap String α) :=
  Json.mkObj (names.toList.map fun (k,v) => (k,toJson v))

private def fields (s : Source.FileExports) : List (String × Json) :=
  [("core",nameObject s.procedures),("nominals",nameObject s.nominals),
   ("templates",nameObject s.templates),("codes",nameObject s.codes),
   ("tables",nameObject s.tables),("protocols",nameObject s.protocols),
   ("inherent",Json.mkObj (s.inherent.toList.map fun (n,ms) => (n,nameObject ms)))]

private def readExports (j : Json) : Result Source.FileExports := do
  return {
    procedures := ← readNames j "core", nominals := ← readNames j "nominals"
    templates := ← readNames j "templates", codes := ← readNames j "codes"
    tables := ← readNames j "tables", protocols := ← readNames j "protocols"
    inherent := ← readMap (readMap fromJson?) (← j.getObjVal? "inherent") }

/-- Only private template scopes carry qualifiers and method selections. -/
instance : ToJson Source.FileExports where
  toJson s :=
    let members := fields s
    let members := if s.selections.isEmpty then members else
      ("selected",toJson (s.selections.toArray.qsort (· < ·))) :: members
    Json.mkObj (("methods",nameObject s.methods) :: ("imports",nameObject s.imports) :: members)

instance : FromJson Source.FileExports where
  fromJson? j := do
    let s ← readExports j
    let names ← j.getObjValAs? (Option (Array String)) "selected"
    return {s with methods := ← readNames j "methods",imports := ← readNames j "imports",
                   selections := Std.HashSet.ofArray (names.getD #[])}

def Interface.publish (m : Interface) : Json :=
  Json.mkObj ([("module",toJson m.name),("package",toJson m.package),("origin",toJson m.origin)] ++ fields m.exports)

def Interface.fromApi (j : Json) : Result Interface := do
  let name ← j.getObjValAs? String "module"
  let package ← j.getObjValAs? String "package"
  return ⟨package,name,← readExports j⟩

end Vive.Surface.Package
