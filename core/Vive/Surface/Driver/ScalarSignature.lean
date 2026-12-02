-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import Vive.Surface.Driver.SignatureJson

namespace Vive.Surface.Driver

private def modeName : ParamMode → String
  | .value => "val"
  | .view => "read"
  | .edit => "edit"
  | .take => "take"

/-- Ground signatures include the inferred contracts of private helpers. Numeric
    schemes have a checked lexical header and acquire ground types at each call. -/
private def scalarContract (p : Program) (name : String) (fn : FunctionDecl) :
    List (String × String × String) × String :=
  if fn.typeParameters.isEmpty then
    let sig := p.checked.types.signatures.get! name
    let loans := p.checked.types.residentInputs.getD name #[]
    let params := sig.params.mapIdx fun i (n,t) =>
      let origin := (loans.find? (·.residentInput == i)).map (fun r => "@" ++ sig.params[r.parentInput]!.1)
      (n,t.spelling ++ origin.getD "",modeName sig.modes[i]!)
    (params.toList,sig.result.spelling)
  else
    let params := fn.params.map fun param => (param.name.text,param.type.get!.spelling,modeName param.mode)
    (params.toList,fn.result.get!.spelling)

/-- Enumerate callable source spellings in the entry's lexical scope. The linked
    declarations retain their original visibility even after private lowering.
    Multiple qualifiers can designate the same declaration. -/
def scalarSignatureInfos (p : Program) (only : Option String := none) : Array SignatureInfo := Id.run do
  let root := p.graph.modules[0]!
  let mut qualifiers : Std.HashMap String (Array String) := {}
  for dep in root.parsed.imports do
    qualifiers := qualifiers.alter dep.path.text fun aliases =>
      some ((aliases.getD #[]).push (dep.alias.text ++ "."))
  let mut infos := #[]
  for (_,unit) in p.linked.units do
    let isLocal := unit.name.text == p.graph.root
    let prefixes := if isLocal then #[""] else qualifiers.getD unit.name.text #[]
    if prefixes.isEmpty then continue
    for d in unit.declarations do
      let .function fn := d.value | continue
      let origin := p.linked.origins.get! d.name.text
      unless isLocal || origin.public do continue
      for qualifier in prefixes do
        let name := qualifier ++ origin.name
        if only.any (· != name) then continue
        let (parameters,result) := scalarContract p d.name.text fn
        let args := String.intercalate ", " (parameters.map (·.1))
        infos := infos.push {
          name
          kind := if p.providers.contains d.name.text then "provider" else "function"
          scope := if isLocal then "local" else "imported"
          public_ := origin.public
          file := origin.path, line := d.name.line, column := d.name.column
          typeParams := (fn.typeParameters.map (·.text)).toList
          effects := if fn.typeParameters.isEmpty then
            (p.checked.types.signatures.get! d.name.text).effects.toList else []
          parameters
          success := [("result",result)]
          calls := [("expression", name ++ "(" ++ args ++ ")")]
        }
  return infos

def scalarSignatures (p : Program) (only : Option String) : Except String Lean.Json :=
  signatureReport p.graph.modules[0]!.label only (scalarSignatureInfos p only)

end Vive.Surface.Driver
