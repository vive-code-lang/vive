-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Forward
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Pipeline

/-! Check the combined local source, required definitions and shared
    contracts. Core-only packages use the imported signature environment. -/
namespace Vive.Surface.Package

structure ImportedTypes where
  units : Array (String × ParsedModule)
  env : TypeEnv

def ImportedTypes.load (scope : Scope) : Result ImportedTypes := do
  let mut types := #[]
  for (_,m) in scope.modules do types := types.push (m.path,← typeUnit scope m)
  let inherited := scope.modules.fold (init := ({} : Std.HashMap String String)) fun all _ m =>
    m.carriers.fold (init := all) fun acc k v => acc.insert k v
  let env ← addSignatures scope (← Elaboration.environment types {ownerTypes := inherited})
  return ⟨types,env⟩

structure CheckedSources where
  pipeline : Option Pipeline
  env : TypeEnv

namespace CheckedSources

abbrev Units := Array (String × ParsedModule)

def authored (sources : Units) :=
  Std.HashSet.ofList (sources.toList.flatMap fun (_,u) => u.declarations.toList.map (·.name.text))

def parameters (scope : Scope) (present : Std.HashSet String) : Array (String × String × Array ParamDecl) := Id.run do
  let mut params := #[]
  for (_,m) in scope.modules do
    for n in m.order do
      let symbol := memberName m.package m.name n
      unless present.contains symbol do params := params.push (m.path,symbol,m.members[n]!.params)
  return params

def supplement (types : Units) (present : Std.HashSet String) :=
  types.filterMap fun (p,u) =>
    let ds := u.declarations.filter (!present.contains ·.name.text)
    if ds.isEmpty then none else some (p,{u with declarations := ds})

def external (env : TypeEnv) (units : Units) : Std.HashSet String := Id.run do
  let mut names := Std.HashSet.ofList (env.signatures.toList.map Prod.fst)
  for (_,u) in units do
    for d in u.declarations do
      if d.value matches .function {body := .provider ..,..} then names := names.erase d.name.text
  return names

def read (scope : Scope) (sources : Units) (imported : ImportedTypes) (provider : Option Provider.Catalog)
    (publicNames : Std.HashSet String) : Result CheckedSources := do
  let present := authored sources
  let params := parameters scope present
  if sources.isEmpty then
    return ⟨none,← Ownership.Signatures.imported imported.env params⟩
  let units ← resolveForwards (sources ++ supplement imported.units present) scope imported.env.signatures
  let checked ← Pipeline.checkUnits units imported.env provider publicNames (external imported.env units) (externalParams := params)
  if let some scheme := checked.checked.numericSchemes.find? (!·.calls.isEmpty) then
    failAt scheme.path scheme.decl.name.toSite "S_UNSUPPORTED" "package schemes cannot depend on helper procedures"
  return ⟨some checked,checked.checked.types⟩

end CheckedSources
end Vive.Surface.Package
