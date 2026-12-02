-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Surface.Driver.SignatureJson

namespace Vive.Surface.Package
open Lean

private def signatureMode : ParamMode -> String
  | .value => "val" | .view => "read" | .edit => "edit" | .take => "take"

def callableInfo (m : Interface) (name : Token) (params : Array ParamDecl)
    (result : TypeRef) (binders : Array Token := #[]) (effects : Array Token := #[]) :
    Driver.SignatureInfo := Id.run do
  let qualifier := (m.name.splitOn ".").getLast!
  let target := qualifier ++ "." ++ name.text
  let arguments := String.intercalate ", " (params.toList.map (fun p => p.name.text))
  let package := (m.package.splitOn "@").head!
  return {
    name := m.name ++ "." ++ name.text
    kind := "function", scope := "package", public_ := true
    file := m.origin, line := name.line, column := name.column
    typeParams := binders.toList.map (fun t => t.text)
    effects := effects.toList.map (fun t => t.text)
    parameters := params.toList.map (fun p =>
      (p.name.text,p.type.get!.spelling ++ (p.origin.map ("@" ++ ·.text)).getD "",signatureMode p.mode))
    success := [("result",result.spelling)]
    calls := [("import","import " ++ package ++ "." ++ m.name ++ " as " ++ qualifier ++ ";"),
      ("expression",target ++ "(" ++ arguments ++ ")")]
  }

/-- Inspect public logical Surface contracts after normal package admission. Every
    required definition is parsed/preflighted even when only one row is requested.
    This projection grants neither physical entry access nor native ABI authority. -/
def callableSignatures (identity : String) (logical : Json) (entry : Option String) : Result Json := do
  let modules <- (<- jsonPairs logical).mapM fun (key,api) => do
    let m <- Interface.fromApi api
    unless key == m.origin do throw "package signature key disagrees with its canonical module origin"
    return m
  let mut infos := #[]
  for m in modules do
    unless m.package == identity do continue
    if let some selected := entry then
      for (name,_) in m.core do
        if selected == m.name ++ "." ++ name && !m.members.contains name && !m.schemes.contains name then
          failAt m.path (Site.atPosition 1 1) "S_UNSUPPORTED"
            "package signature supports logical Surface contracts; use the source signature query for a physical Core procedure"
    for (name,f) in m.members do
      if m.privateFinalizers.contains name || !f.public then
        if entry == some (m.name ++ "." ++ name) then
          failAt m.path (Site.atPosition 1 1) "S_VISIBILITY"
            s!"procedure {m.name}.{name} is private"
        continue
      infos := infos.push (callableInfo m f.name f.params f.result #[] f.effects)
    for (_,scheme) in m.schemes do
      let #[d] := scheme.unit.declarations | throw "invalid checked package scheme unit"
      let .function f := d.value | throw "invalid checked package scheme declaration"
      infos := infos.push (callableInfo m d.name f.params f.result.get! f.typeParameters)
  Driver.signatureReport identity entry infos

end Vive.Surface.Package
