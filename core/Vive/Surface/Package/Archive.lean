-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Lean.Data.Json.FromToJson

namespace Vive.Surface.Package
open Lean

def jsonPairs (j : Json) : Result (List (String × Json)) := do
  return (← j.getObj?).fold (fun xs k v => (k,v) :: xs) []

private def readNames [FromJson α] (j : Json) (key : String) : Result (Std.HashMap String α) := do
  let rows ← jsonPairs (← j.getObjVal? key)
  rows.foldlM (fun table (n,v) => do return table.insert n (← fromJson? v)) {}

private def nameObject [ToJson α] (names : Std.HashMap String α) :=
  Json.mkObj (names.toList.map fun (k,v) => (k,toJson v))

def Interface.publish (m : Interface) : Json :=
  Json.mkObj [("module",toJson m.name),("package",toJson m.package),("origin",toJson m.origin),
    ("core",nameObject m.core),("nominals",nameObject m.nominals),
    ("templates",nameObject m.exports.templates),("codes",nameObject m.exports.codes),
    ("tables",nameObject m.exports.tables),("protocols",nameObject m.exports.protocols)]

def Interface.fromApi (j : Json) : Result Interface := do
  let name ← j.getObjValAs? String "module"
  let package ← j.getObjValAs? String "package"
  let exports := {
    procedures := ← readNames j "core", nominals := ← readNames j "nominals"
    templates := ← readNames j "templates", codes := ← readNames j "codes"
    tables := ← readNames j "tables", protocols := ← readNames j "protocols" : Source.FileExports }
  return ⟨package,name,exports⟩

end Vive.Surface.Package
