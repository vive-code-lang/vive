-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import Vive.Surface.ModuleGraph.Providers
import Vive.Surface.Driver.Wire

namespace Vive.Surface.Authoring
open Lean

def fileOverrides (obj : Json) : Except String (Std.HashMap String String) := do
  let some fileData := Driver.field? obj "files" | return {}
  (← fileData.getObj?).foldM (fun (files : Std.HashMap String String) name value =>
    return files.insert name (← value.getStr?)) {}

/-- Named imports search both libraries. Only the lexical graph reader
    requires the local path to stay inside its module root. -/
structure LibraryLookup where
  label : String
  named : Bool
  root : Option String

/-- Source bytes and all the logical paths that resolved to them. -/
structure CapturedSources where
  capture : ModuleCapture
  texts : Std.HashMap String String
  imports : Json
  lookups : Std.HashMap (String × String) LibraryLookup := {}

def CapturedSources.ofGraph (g : ModuleGraph) : CapturedSources :=
  ⟨g.capture, Std.HashMap.ofList (g.modules.toList.map fun u => (u.path,u.source)), importsJson g.modules[0]!.parsed, {}⟩

def CapturedSources.filesJson (s : CapturedSources) (lib : ModuleGraph.Libraries) : Json :=
  .arr <| s.capture.logicalFiles.map fun (logical,path) =>
    let row := Json.mkObj [("logical",toJson logical),("path",toJson path),("source",toJson (s.texts.get! path))]
    let lookup := s.lookups.getD (logical,path) ⟨logical,true,some "."⟩
    if ModuleGraph.standardLabel lookup.label then
      let paths := (lib.paths lookup.label lookup.named).map System.FilePath.toString
      (row.setObjVal! "fallbacks" (toJson paths)).setObjVal! "moduleRoot" (toJson lookup.root)
    else row

def graphJson (g : ModuleGraph) (lib : ModuleGraph.Libraries) : Json :=
  Json.mkObj [("root",outline g.modules[0]!.parsed),("files",(CapturedSources.ofGraph g).filesJson lib),
              ("inferredProviders",toJson ((lib.providers g).map System.FilePath.toString)),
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
    let graph ← ModuleGraph.load path (Driver.string? obj "source") (← IO.ofExcept <| fileOverrides obj)
    return graphJson graph (← ModuleGraph.libraries)
  | _ => throw <| IO.userError s!"unknown authoring request {op}"

end Vive.Surface.Authoring
