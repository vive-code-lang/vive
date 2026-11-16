-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import Vive.Surface.ModuleGraph
import Vive.Surface.Driver.Wire

namespace Vive.Surface.Authoring
open Lean

def fileOverrides (obj : Json) : Except String (Std.HashMap String String) := do
  let some fileData := Driver.field? obj "files" | return {}
  (← fileData.getObj?).foldM (fun (files : Std.HashMap String String) name value =>
    return files.insert name (← value.getStr?)) {}

/-- Every logical path is kept, including distinct spellings that resolve to the same file. -/
def graphJson (g : ModuleGraph) : Json := Id.run do
  let sources := Std.HashMap.ofList (g.modules.toList.map fun u => (u.path,u.source))
  let files := g.logicalFiles.map fun (logical,path) => Json.mkObj [
    ("logical",toJson logical),("path",toJson path),("source",toJson (sources.get! path))]
  return Json.mkObj [("root",outline g.modules[0]!.parsed),("files",toJson files),("capture",toJson g.capture),
    ("limits",Json.mkObj [("modules",toJson 32),("bytes",toJson (256*1024)),
                         ("depth",toJson 16),("per_file_bytes",toJson 65536)])]

def parseRequest (op : String) (obj : Json) : IO Json := do
  let path ← Driver.stringField obj "path"
  match op with
  | "authoring-fragment" =>
    IO.ofExcept <| fragment path (← Driver.stringField obj "source")
    return Json.null
  | "authoring-parse" =>
    return outline (← IO.ofExcept <| parseModule path (← Driver.stringField obj "source"))
  | "authoring-graph" =>
    return graphJson (← ModuleGraph.load path (Driver.string? obj "source") (← IO.ofExcept <| fileOverrides obj))
  | _ => throw <| IO.userError s!"unknown authoring request {op}"

end Vive.Surface.Authoring
