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

/-- Source bytes and all the logical paths that resolved to them. -/
structure CapturedSources where
  capture : ModuleCapture
  texts : Std.HashMap String String
  imports : Json

def CapturedSources.ofGraph (g : ModuleGraph) : CapturedSources :=
  ⟨g.capture, Std.HashMap.ofList (g.modules.toList.map fun u => (u.path,u.source)), importsJson g.modules[0]!.parsed⟩

def CapturedSources.filesJson (s : CapturedSources) : Json :=
  .arr <| s.capture.logicalFiles.map fun (logical,path) => Json.mkObj [
    ("logical",toJson logical),("path",toJson path),("source",toJson (s.texts.get! path))]

def graphJson (g : ModuleGraph) : Json :=
  Json.mkObj [("root",outline g.modules[0]!.parsed),("files",(CapturedSources.ofGraph g).filesJson),
              ("capture",toJson g.capture)]

def parseRequest (op : String) (obj : Json) : IO Json := do
  let path ← Driver.stringField obj "path"
  match op with
  | "authoring-fragment" =>
    let openLine ← IO.ofExcept <| fragmentBoundary path (← Driver.stringField obj "source")
    return if (obj.getObjValAs? Bool "reportBoundary").toOption.getD false then .bool openLine else Json.null
  | "authoring-parse" =>
    return outline (← IO.ofExcept <| parseModule path (← Driver.stringField obj "source"))
  | "authoring-graph" =>
    return graphJson (← ModuleGraph.load path (Driver.string? obj "source") (← IO.ofExcept <| fileOverrides obj))
  | _ => throw <| IO.userError s!"unknown authoring request {op}"

end Vive.Surface.Authoring
