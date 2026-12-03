-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Body
import Vive.Surface.Export.Sharing
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Elaboration
import Vive.Surface.Effects
import Vive.Surface.Concurrency.Admission
import Vive.Surface.Ownership
import Vive.Surface.Ownership.ProductShape
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Profiles
import Vive.Surface.Provider.Prepare

namespace Vive.Surface

/-- Resolved Source modules enter one elaboration and admission pipeline. Physical layouts
    are supplied afterwards, by a standalone export, framed definition or package boundary. -/
structure Pipeline where
  units : Array (String × ParsedModule)
  checked : CheckedModule
  providers : Provider.Plans
  ownership : Array Ownership.Plan
  deriving Inhabited

namespace Pipeline

def checkUnits (units : Array (String × ParsedModule)) (imports : TypeEnv := {})
    (provider : Option Provider.Catalog := none) (publicNames : Std.HashSet String := {})
    (externals : Std.HashSet String := {}) (singleOwner : Std.HashSet String := {})
    (refusalEvidence := false) (externalParams : Array (String × String × Array ParamDecl) := #[]) :
    Except String Pipeline := do
  let headers ← Elaboration.environment units imports
  if !headers.resources.isEmpty then
    Ownership.Signatures.admit headers units publicNames
  let (types,providers) ← Provider.prepareModule units headers provider externals
  let types ← Ownership.Signatures.imported types externalParams
  let mut checked <- Effects.check (<- Elaboration.checkPrepared units types externals publicNames) publicNames
  Concurrency.validate checked
  let mut ownership := #[]
  if !checked.types.resources.isEmpty then
    checked ← Ownership.Signatures.resolved checked
    ownership ← Ownership.checkUnits units checked.types checked.functions singleOwner
      (if refusalEvidence then some providers else none)
    checked := {checked with functions := checked.functions.map fun fn =>
      let sites := ownership.findSome? (fun plan => plan.functions[fn.decl.name.text]?.map (·.residents))
      let returns := ownership.findSome? (fun plan => plan.functions[fn.decl.name.text]?.map (fun checkedPlan => checkedPlan.residentReturns))
      {fn with residentSites := sites.getD {},residentReturns := returns.getD {}}}
  return {units, checked, providers, ownership}

/-- Share the admitted ownership decisions with both lowering routes. -/
def operandTemps (p : Pipeline) (name : String) : SiteMap (Array (Option Ownership.OperandTemp)) := Id.run do
  for plan in p.ownership do
    if let some fn := plan.functions[name]? then return fn.operands
  return {}

abbrev Declarations := Std.HashMap String (Array Source.Declaration)

def collectBody (p : Pipeline) (layouts : Std.HashMap String ProcedureLayout)
    (state : GeneratedHelpers × Declarations) (f : CheckedFunction) : Except String (GeneratedHelpers × Declarations) := do
  let (helpers,byPath) := state
  let .function decl := f.decl.value | return state
  unless decl.body matches .statements .. | .framed .. do return state
  let name := f.decl.name.text
  let some layout := layouts[name]? | failAt f.path f.decl.name.toSite "S_SIGNATURE" s!"missing physical frame for {name}"
  let group ← lowerProcedureGroup f.path p.checked.types f layout layouts p.providers (p.operandTemps name)
  let (seen,group) := helpers.collect group f.path
  return (seen,byPath.alter f.path fun ds => some (ds.getD #[] ++ group))

def nominalUnits (p : Pipeline) : Declarations := Id.run do
  let types := p.checked.types
  let nominals := Ownership.declarations types
  if nominals.isEmpty then return {}
  -- A private product or variant must live with its constructors. The
  -- first file of a package need not be the file introducing that type.
  let mut homes : Std.HashMap String String := {}
  for (path,unit) in p.units do
    for d in unit.declarations do
      let ty := match types.signatures[d.name.text]? with
        | some sig => sig.result
        | none => .named d.name.text
      if let some raw := Ownership.coreType? types ty then
        if !homes.contains raw || d.value matches .record .. | .sum .. then
          homes := homes.insert raw path
  let mut declarations : Std.HashMap String (Array Source.Declaration) := {}
  for d in nominals do
    let path := homes.getD (Frame.TypeNames.declared? d).get! p.units[0]!.1
    declarations := declarations.alter path fun ds => some ((ds.getD #[]).push d)
  return declarations

/-- Materialize exactly the implementations supplied by this source set. External signatures
    remain links to their provider or package. Generated task helpers follow their parent. -/
def lowerUnits (p : Pipeline) (layouts : Std.HashMap String ProcedureLayout) :
    Except String (Array (String × Array Source.Declaration)) := do
  let (_,bodies) ← p.checked.functions.foldlM (p.collectBody layouts) ({},{})
  let byPath := p.nominalUnits.fold (fun out path ds => out.insert path (ds ++ out.getD path #[])) bodies
  return p.units.map fun (path,_) => (path,byPath.getD path #[])

def layouts (p : Pipeline) (symbol : CheckedFunction → String) (visible : CheckedFunction → Bool) :=
  p.checked.functions.foldl (init := ({} : Std.HashMap String ProcedureLayout)) fun m f =>
    m.insert f.decl.name.text (defaultLayout p.checked.types f (symbol f) (!visible f))

end Pipeline
end Vive.Surface
