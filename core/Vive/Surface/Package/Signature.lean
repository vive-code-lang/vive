-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive
import Vive.Surface.Package.Reexports
import Vive.Surface.Driver.ValueParameter

namespace Vive.Surface.Package
open Lean

/-- One public spelling and the checked definition it selects, including reexports. -/
structure ExportedName where
  source : Interface
  localName : String
  symbol : String

def ExportedName.name (e : ExportedName) : String :=
  if e.source.name.isEmpty then e.localName else e.source.name ++ "." ++ e.localName

def exportedNames (identity : String) (modules : List Interface)
    (select : Interface → Std.HashMap String String := Interface.core) : List ExportedName :=
  (modules.filter (·.package == identity)).flatMap fun m =>
    (select m).toList.map fun (label,symbol) => ⟨m,label,symbol⟩

/-- Stored frames use canonical worker types. Recover source names from
    the admitted nominal bindings, preserving nested types and place anchors. -/
def frameTypeNames (scope : Scope) (here : Interface) : Frame.TypeNames := Id.run do
  let mut types : Frame.TypeBindings := {}
  for (_,m) in scope.modules do
    let qualifier := if m.origin == here.origin then ""
      else if (scope.binding? here m.name).toOption.any (·.origin == m.origin) then m.name ++ "."
      else reexportQualifier scope here m ++ "."
    for (name,symbol) in m.nominals do types := types.insert symbol (qualifier ++ name)
  return {bindings := types}

def callableInfo (m : Interface) (name : Token) (params : Array ParamDecl)
    (result : TypeRef) (binders : Array Token := #[]) (effects : Array Token := #[]) :
    Driver.SignatureInfo := Id.run do
  let qualifier := Identifier.short m.name
  let target := qualifier ++ "." ++ name.text
  let arguments := String.intercalate ", " (params.toList.map (fun p => p.name.text))
  return {
    name := m.name ++ "." ++ name.text
    kind := "function", scope := "package", public_ := true
    file := m.origin, line := name.line, column := name.column
    typeParams := binders.toList.map (fun t => t.text)
    effects := effects.toList.map (fun t => t.text)
    parameters := params.toList.map Driver.SignatureParameter.declared
    success := [("result",result.spelling)]
    callTemplates := [("import","import " ++ m.qualifiedName ++ " as " ++ qualifier ++ ";"),
      ("expression",target ++ "(" ++ arguments ++ ")")]
  }

/-- Decode one logical map entry with its package identity. -/
def signatureModule (pair : String × Json) : Result Interface := do
  let m ← Interface.fromApi pair.2
  unless pair.1 == m.origin do throw "package signature key disagrees with its canonical module origin"
  return m

def signatureModules (logical : Json) : Result (List Interface) := do
  (← jsonPairs logical).mapM signatureModule

def signatureScope (identity : String) (modules : List Interface) : Scope :=
  modules.foldl (fun scope m => scope.add m (m.package == identity)) {}

/-- Core names also include workers implementing logical contracts. -/
def Interface.frameOnly (m : Interface) (name : String) : Bool :=
  !m.members.contains name && !m.schemes.contains name && !m.privateFinalizers.contains name

def checkPhysical (m : Interface) (selected name : String) : Result Unit := do
  if selected == m.name ++ "." ++ name && !m.members.contains name && !m.schemes.contains name then
    failAt m.path (Site.atPosition 1 1) "S_UNSUPPORTED"
      "package signature supports logical Surface contracts; use the source signature query for a physical Core procedure"

def memberInfo? (m : Interface) (entry : Option String) (name : String) (f : Member) :
    Result (Option Driver.SignatureInfo) := do
  if m.privateFinalizers.contains name || !f.public then
    if entry == some (m.name ++ "." ++ name) then
      failAt m.path (Site.atPosition 1 1) "S_VISIBILITY" s!"procedure {m.name}.{name} is private"
    return none
  return some (callableInfo m f.name f.params f.result #[] f.effects)

def schemeInfo (m : Interface) (scheme : SourceScheme) : Result Driver.SignatureInfo := do
  let [d] := scheme.unit.declarations.toList | throw "invalid checked package scheme unit"
  let .function f := d.value | throw "invalid checked package scheme declaration"
  return callableInfo m d.name f.params f.result.get! f.typeParameters

def appendSignatures (identity : String) (entry : Option String)
    (prior : Array Driver.SignatureInfo) (m : Interface) : Result (Array Driver.SignatureInfo) := do
  unless m.package == identity do return prior
  if let some selected := entry then
    m.core.foldM (fun _ name _ => checkPhysical m selected name) ()
  let infos ← m.members.foldM (fun infos name f => do
    match ← memberInfo? m entry name f with
    | some info => return infos.push info
    | none => return infos) prior
  m.schemes.foldM (fun infos _ scheme => return infos.push (← schemeInfo m scheme)) infos

/-- Inspect public logical Surface contracts after normal package admission. Every
    required definition is parsed/preflighted even when only one row is requested.
    This projection grants neither physical entry access nor native ABI authority. -/
def callableSignatures (identity : String) (logical : Json) (entry : Option String) : Result Json := do
  let modules ← signatureModules logical
  let infos ← modules.foldlM (appendSignatures identity entry) #[]
  Driver.signatureReport identity entry infos

end Vive.Surface.Package
