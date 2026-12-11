-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface

/-- Source resources and imported or private carriers need ownership lowering.
    A copyable-only module needs no carrier search or declarations. -/
def TypeEnv.hasOwners (types : TypeEnv) : Bool :=
  !types.resources.isEmpty || !types.ownerTypes.isEmpty || !types.privateCarriers.isEmpty

/-- Layouts count all owners in a product and the most owners in any one
    alternative. A value is linear when at least one path can carry an owner. -/
def TypeEnv.isLinear (types : TypeEnv) (ty : Ty) : Bool :=
  types.ownerCount ty != 0

def TypeEnv.isPending (types : TypeEnv) : Ty → Bool
  | .named n => types.resources[n]? == some none
  | _ => false

def TypeEnv.finalizer? (types : TypeEnv) : Ty → Option String
  | .named n => types.resources.getD n none
  | _ => none

namespace Ownership

/-- Pending roles do not have a synchronous finalizer, so they cannot
    become fields in generated storage. Raw provider roles are checked by
    the operation and resident adapters. -/
private def unfinalized (types : TypeEnv) : Ty → Bool
  | .result ok err => unfinalized types ok || unfinalized types err
  | ty => types.isPending ty

def checkOutcomes (path : String) (m : ParsedModule) (types : TypeEnv) : Except String Unit := do
  if types.resources.isEmpty then return
  for d in m.declarations do
    if types.ownerTypes.contains d.name.text then continue
    let t := Ty.named d.name.text
    if (types.fields t).any (fun f => unfinalized types f.2) then
      failAt path d.name.toSite "S_UNSUPPORTED" "an owning record requires a finalizer for each resource"
    if (types.alternatives t).any (fun a => a.2.any (unfinalized types)) then
      failAt path d.name.toSite "S_RESOURCE" "an owning alternative requires a finalizer for each resource"

/-- Source-qualified names are legal Source input. The separator is escaped so two
    nominally distinct declarations cannot acquire the same private Core identity. -/
private def stamp (s : String) := s.replace "_" "_u" |>.replace "." "_d"

def suggestedCoreType (env : TypeEnv) : Ty → Option String
  | .named n =>
    if env.isResource (.named n) then some (env.ownerTypes.getD n n)
    else if env.records.contains n && env.ownerCount (.named n) > 0 then some ("_surface_product_" ++ stamp n)
    else if env.sums.contains n && env.ownerCount (.named n) > 0 then
      some (env.ownerTypes.getD n ("_surface_variant_" ++ stamp n))
    else none
  | .result good bad => if (suggestedCoreType env good).isSome || (suggestedCoreType env bad).isSome then
      some ("_surface_result_" ++ stamp good.spelling ++ "__" ++ stamp bad.spelling) else none
  | _ => none

/-- Resource and stored variant types use a checked provider identity. Other
    linear carriers get a private identity chosen against the complete module.
    Registered resident roles project the exact Core carrier recorded on the
    role; a type merely containing a resident role acquires no generated
    first-class storage. -/
def coreType? (env : TypeEnv) (ty : Ty) : Option String :=
  if let some role := env.residents[ty.spelling]? then some role.carrier
  else if env.hasResident ty then none
  else env.privateCarriers[ty.spelling]? <|> env.ownerTypes[ty.spelling]? <|> suggestedCoreType env ty

/-- All named shapes have already passed the finite layout check. -/
def copyableRecordShape (env : TypeEnv) (ty : Ty) : Bool :=
  env.isRecord ty && (coreType? env ty).isNone && env.layouts.contains ty.spelling

def copyableOutcomeShape (env : TypeEnv) (ty : Ty) : Bool :=
  env.isOutcome ty && (coreType? env ty).isNone && !env.hasResident ty

def copyableMatchField (env : TypeEnv) (ty : Ty) : Bool :=
  env.isScalar ty || copyableRecordShape env ty || copyableOutcomeShape env ty

abbrev copyableMatchResult := copyableMatchField

/-- Resident returns copy their full typed value before releasing the loan. -/
abbrev residentReturnShape := copyableMatchResult

end Ownership
end Vive.Surface
