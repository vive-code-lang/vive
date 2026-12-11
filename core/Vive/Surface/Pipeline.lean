-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pipeline.Model
import Vive.Surface.Elaboration
import Vive.Surface.Effects
import Vive.Surface.Concurrency.Admission
import Vive.Surface.Ownership.Check
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Provider.Prepare

/-! Check linked units together and retain the functions and plans used by
    authoring queries, standalone exports and package compilation. -/
namespace Vive.Surface.Pipeline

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
  let mut ownership : Ownership.Plans := {}
  if !checked.types.resources.isEmpty then
    checked ← Ownership.Signatures.resolved checked
    ownership ← Ownership.checkUnits units checked singleOwner
      (if refusalEvidence then some providers else none)
    checked := {checked with functions := checked.functions.map fun fn =>
      let plan := ownership.getD fn.decl.name.text {}
      {fn with residentSites := plan.residents, residentReturns := plan.residentReturns}}
  return {units, checked, providers, ownership}

end Vive.Surface.Pipeline
