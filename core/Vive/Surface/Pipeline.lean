-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Body
import Vive.Surface.Elaboration
import Vive.Surface.Effects
import Vive.Surface.Concurrency.Admission
import Vive.Surface.Ownership
import Vive.Surface.Ownership.ProductShape
import Vive.Surface.Ownership.ScopeBudget
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Ownership.ProductBodies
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
  scopeCost : Nat := 0
  deriving Inhabited

namespace Pipeline

def checkUnits (units : Array (String × ParsedModule)) (imports : TypeEnv := {})
    (provider : Option Provider.Catalog := none) (publicNames : Std.HashSet String := {})
    (externals : Std.HashSet String := {}) (ownerLimit := 4) (singleOwner : Std.HashSet String := {})
    (failureScopes : Profiles.FailureScopes.Profile := {})
    (countOwnerLimit : Option Nat := none) : Except String Pipeline := do
  let headers ← Elaboration.environment units imports
  if !headers.resources.isEmpty then
    Ownership.Signatures.admit headers units publicNames
    Ownership.ProductBodies.admit headers units
  let (types,providers) ← Provider.prepareModule units headers provider externals
  if !types.resources.isEmpty then Ownership.Product.admit types providers units
  let mut checked <- Effects.check (<- Elaboration.checkPrepared units types externals publicNames) publicNames
  Profiles.checkSigned checked provider.isSome
  Concurrency.validate checked
  let mut ownership := #[]
  if !checked.types.resources.isEmpty then
    Ownership.Signatures.resolved checked publicNames
    let storedProviders := providers.fold (init := ({} : Std.HashSet String)) fun names name plan =>
      if plan.stored.isSome then names.insert name else names
    let phasePermission := Ownership.Iteration.classify units checked.types providers
    ownership <- Ownership.checkUnits units checked.types checked.functions ownerLimit singleOwner storedProviders phasePermission failureScopes countOwnerLimit
    let mut roots : Std.HashSet String := {}
    for plan in ownership do
      for (_,function) in plan.functions do
        roots := function.residentRoots.fold (fun found name => found.insert name) roots
    unless roots.isEmpty do
      Elaboration.Templates.checkPure checked.types checked.functions roots "resident scalar work"
    checked := {checked with functions := checked.functions.map fun fn =>
      let sites := ownership.findSome? (fun plan => plan.functions[fn.decl.name.text]?.map (·.residents))
      let returns := ownership.findSome? (fun plan => plan.functions[fn.decl.name.text]?.map (fun checkedPlan => checkedPlan.residentReturns))
      {fn with residentSites := sites.getD {},residentReturns := returns.getD {}}}
  let scopeCost ← Ownership.scopeCost units checked ownership
  return {units, checked, providers, ownership, scopeCost}

/-- Share the admitted ownership decisions with both lowering routes. -/
def operandTemps (p : Pipeline) (name : String) : SiteMap (Array (Option Ownership.OperandTemp)) := Id.run do
  for plan in p.ownership do
    if let some fn := plan.functions[name]? then return fn.operands
  return {}

/-- Materialize exactly the implementations supplied by this source set. External signatures
    remain links to their provider or package. Generated task helpers follow their parent. -/
def lowerUnits (p : Pipeline) (layouts : Std.HashMap String ProcedureLayout) :
    Except String (Array (String × Array Source.Declaration)) := do
  let mut byPath : Std.HashMap String (Array Source.Declaration) := {}
  for f in p.checked.functions do
    let .function decl := f.decl.value | continue
    unless decl.body matches .statements .. | .framed .. do continue
    let name := f.decl.name.text
    let some layout := layouts[name]? | failAt f.path f.decl.name.toSite "S_SIGNATURE" s!"missing physical frame for {name}"
    let group ← lowerProcedureGroup f.path p.checked.types f layout layouts p.providers (p.operandTemps name)
    byPath := byPath.alter f.path (fun ds => some (ds.getD #[] ++ group))
  let nominals := Ownership.declarations p.checked.types
  return p.units.mapIdx fun i (path,_) => (path,(if i == 0 then nominals else #[]) ++ byPath.getD path #[])

def layouts (p : Pipeline) (symbol : CheckedFunction → String) (visible : CheckedFunction → Bool) :=
  p.checked.functions.foldl (init := ({} : Std.HashMap String ProcedureLayout)) fun m f =>
    m.insert f.decl.name.text (defaultLayout p.checked.types f (symbol f) (!visible f))

end Pipeline
end Vive.Surface
