-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Authoring.Syntax
import Vive.Surface.ModuleGraph.Providers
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
  standard : Std.HashMap (String × String) String := {}

def CapturedSources.filesJson (s : CapturedSources) (lib : System.FilePath) : Json :=
  .arr <| s.capture.logicalFiles.map fun (logical,path) =>
    let row := Json.mkObj [("logical",toJson logical),("path",toJson path),("source",toJson (s.texts.get! path))]
    if let some label := s.standard[(logical,path)]? then
      row.setObjVal! "library" (toJson (lib / label).toString)
    else row

def parseRequest (op : String) (obj : Json) : IO Json := do
  let path ← Driver.stringField obj "path"
  match op with
  | "authoring-fragment" =>
    IO.ofExcept <| fragment path (← Driver.stringField obj "source")
    return .null
  | "authoring-parse" =>
    return ← IO.ofExcept <| outline path (← Driver.stringField obj "source")
  | _ => throw <| IO.userError s!"unknown authoring request {op}"

end Vive.Surface.Authoring
