-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import Vive.Surface.Driver.ValueParameter

namespace Vive.Surface.Driver

/-- Visible declarations of one value module, without its syntax trees. -/
structure ValueNames where
  root : String
  origins : Std.HashMap String Origin
  qualifiers : Std.HashMap String (Array String)
  preferred : Std.HashMap String String

def ValueNames.ofFrontend (p : Frontend) : ValueNames := Id.run do
  let mut qualifiers : Std.HashMap String (Array String) := {}
  for dep in p.graph.modules[0]!.parsed.imports do
    qualifiers := qualifiers.alter dep.path.text fun aliases =>
      some ((aliases.getD #[]).push (dep.alias.text ++ "."))
  let preferred := qualifiers.map fun _ xs => xs.foldl preferredSpelling xs[0]! 1
  return ⟨p.graph.root,p.linked.origins,qualifiers,preferred⟩

def ValueNames.lookup? (names : ValueNames) (n : String) : Option String := do
  let origin ← names.origins[n]?
  if origin.moduleName == names.root then return origin.name
  guard origin.public
  return (← names.preferred[origin.moduleName]?) ++ origin.name

private def visibleType (lookup? : String → Option String) : Ty → Ty
  | .named n => .named ((lookup? n).getD n)
  | .result a b => .result (visibleType lookup? a) (visibleType lookup? b)
  | t => t

def valueTypeSpelling (lookup? : String → Option String) (ty : Ty) :=
  (visibleType lookup? ty).spelling

/-- Ground signatures include the inferred contracts of private helpers. Numeric
    schemes have a checked lexical header and acquire ground types at each call. -/
private def scalarContract (p : Program) (spelling : Ty → String) (name : String) (fn : FunctionDecl) :
    List SignatureParameter × String :=
  if fn.typeParameters.isEmpty then
    let sig := p.checked.types.signatures.get! name
    let loans := p.checked.types.residentInputs.getD name #[]
    let params := sig.params.mapIdx fun i (n,t) =>
      let origin := (loans.find? (·.residentInput == i)).map (fun r => "@" ++ sig.params[r.parentInput]!.1)
      SignatureParameter.value n (spelling t ++ origin.getD "") sig.modes[i]!
    (params.toList,spelling sig.result)
  else
    let render := fun ref => spelling (p.checked.types.resolve ref)
    (fn.params.toList.map (SignatureParameter.declaredWith render),render fn.result.get!)

/-- Enumerate callable source spellings in the entry's lexical scope. The linked
    declarations retain their original visibility even after private lowering.
    Multiple qualifiers can designate the same declaration. -/
def scalarSignatureInfos (p : Program) (only : Option String := none) : Array SignatureInfo := Id.run do
  let names := ValueNames.ofFrontend p.toFrontend
  let spelling := valueTypeSpelling names.lookup?
  let mut infos := #[]
  for (_,unit) in p.linked.units do
    let isLocal := unit.name.text == p.graph.root
    let prefixes := if isLocal then #[""] else names.qualifiers.getD unit.name.text #[]
    if prefixes.isEmpty then continue
    for d in unit.declarations do
      let .function fn := d.value | continue
      -- A frame projected for a value caller still has its own logical signature.
      if !p.graph.frames.isEmpty && fn.body matches .framed .. then continue
      let origin := p.linked.origins.get! d.name.text
      unless isLocal || origin.public do continue
      for qualifier in prefixes do
        let name := qualifier ++ origin.name
        if only.any (· != name) then continue
        let (parameters,result) := scalarContract p spelling d.name.text fn
        let args := String.intercalate ", " (parameters.map (·.name))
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
          callTemplates := [("expression", name ++ "(" ++ args ++ ")")]
        }
  return infos

def scalarSignatures (p : Program) (only : Option String) : Except String Lean.Json :=
  signatureReport p.graph.modules[0]!.label only (scalarSignatureInfos p only)

end Vive.Surface.Driver
