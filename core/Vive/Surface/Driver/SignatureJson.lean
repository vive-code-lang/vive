-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Token

namespace Vive.Surface.Driver
open Lean

structure FrameSummary where
  entry : List String
  ok : List String
  err : List String
  deriving ToJson

/-- One caller-visible input. A default is an exact integer, including
    literals wider than the safe JSON number range. -/
structure SignatureParameter where
  name : String
  type : String
  mode : String
  default? : Option Int := none

def SignatureParameter.report (p : SignatureParameter) : Json :=
  Json.mkObj <| [("name",toJson p.name),("type",toJson p.type),("mode",toJson p.mode)] ++
    p.default?.toList.map (fun n => ("default",toJson (toString n)))

/-- Source-level information available to an agent writing a call. Templates use
    the callee's formal names so they can be substituted positionally. -/
structure SignatureInfo where
  name : String
  kind : String
  scope : String
  public_ : Bool
  file : String
  line : Nat
  column : Nat
  typeParams : List String := []
  typeBounds : List (String × String) := []
  effects : List String := []
  parameters : List SignatureParameter := []
  success : List (String × String) := []
  failure : List (String × String) := []
  /-- Logical editor queries need neither lowered slots nor call examples. -/
  callTemplates : Thunk (List (String × String))
  physical? : Option (Thunk FrameSummary) := none

def SignatureInfo.calls (s : SignatureInfo) := s.callTemplates.get

def SignatureInfo.frame (s : SignatureInfo) := s.physical?.map (·.get)

private def places (xs : List (String × String)) : Json :=
  toJson (xs.map fun (name,ty) => Json.mkObj [("name",name),("type",ty)])

def SignatureInfo.roles (i : SignatureInfo) (parameter := SignatureParameter.report) : List (String × Json) :=
  [("type_params",toJson i.typeParams), ("parameters",toJson (i.parameters.map parameter)),
   ("success",places i.success), ("failure",places i.failure)] ++
    (if i.typeBounds.isEmpty then [] else
      [("type_bounds", Json.mkObj (i.typeBounds.map fun (p,k) => (p,toJson k)))]) ++
    (if i.effects.isEmpty then [] else [("effects",toJson i.effects)]) ++
    i.frame.toList.map (fun f => ("frame",toJson f))

def SignatureInfo.report (i : SignatureInfo) : Json :=
  Json.mkObj <| [
    ("name",toJson i.name), ("kind",toJson i.kind), ("scope",toJson i.scope), ("public",toJson i.public_),
    ("declaration",Json.mkObj [("file",i.file),("line",toJson i.line),("column",toJson i.column)]),
    ("calls",toJson (i.calls.map fun (form,s) => Json.mkObj [("form",form),("text",s)]))
  ] ++ i.roles

def signatureReport (path : String) (entry : Option String) (infos : Array SignatureInfo) :
    Except String Json := do
  let infos := infos.filter fun i => entry.all (· == i.name)
  if let some name := entry then
    if infos.isEmpty then
      failAt path (Site.atPosition 1 1) "S_SIGNATURE"
        s!"no callable '{name}' in this module's scope. Query without a name to list the visible signatures"
  let ordered := infos.toList.mergeSort (·.name ≤ ·.name)
  return Json.mkObj [("signatures",.arr (ordered.toArray.map SignatureInfo.report))]

end Vive.Surface.Driver
