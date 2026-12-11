-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface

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

/-- A scoped failure can keep its primary error or replace it with a terminal's error.
    Explicitly consuming an owner removes its obligation under either policy. -/
inductive FailurePolicy where
  | keep | replace
  deriving Inhabited, Repr, BEq

def FailurePolicy.ofString? : String → Option FailurePolicy
  | "keep" => some .keep
  | "replace" => some .replace
  | _ => none

def FailurePolicy.spelling : FailurePolicy → String
  | .keep => "keep"
  | .replace => "replace"

/-- A call operand is identified within its checked function, independently of
    authored binding names and generated source-site ordinals. -/
abbrev OperandId := (Nat × Nat) × Nat

/-- Materialize a checked owning expression in a taking position.
    The original inner site remains the diagnostic and lowering origin. -/
structure OperandTemp where
  identity : OperandId
  source : Site
  ty : Ty
  producer : Option CallTarget
  deriving Inhabited, Repr

abbrev OperandTemps := SiteMap (Array (Option OperandTemp))

abbrev DutyId := Sum (Nat × Nat) OperandId

structure Duty where
  source : Token
  ty : Ty
  retained : Bool := false
  policy : Option FailurePolicy := none
  operand : Option OperandId := none
  deriving Inhabited, Repr

def Duty.identity (d : Duty) : DutyId :=
  match d.operand with
  | some id => .inr id
  | none => .inl d.source.toSite.key

instance : BEq Duty where
  beq a b := a.identity == b.identity && a.ty == b.ty &&
    a.retained == b.retained && a.policy == b.policy

/-- Pending roles do not have a synchronous finalizer, so they cannot
    become fields in generated storage. Raw provider roles are checked by
    the operation and resident adapters. -/
private def unfinalized (types : TypeEnv) : Ty → Bool
  | .result ok err => unfinalized types ok || unfinalized types err
  | ty => types.isPending ty

def checkOutcomes (path : String) (m : ParsedModule) (types : TypeEnv) : Except String Unit := do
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

/-- A type can occur in many fields and signatures. Sort each linear root
    once by spelling to keep generated names independent of hash table order. -/
private def carrierRoots (env : TypeEnv) : List (String × Ty) := Id.run do
  let mut roots : Std.HashSet Ty := {}
  for (name,fields) in env.records do
    roots := roots.insert (.named name)
    for (_,ty) in fields do roots := roots.insert ty
  for (name,arms) in env.sums do
    roots := roots.insert (.named name)
    for (_,fields) in arms do
      for ty in fields do roots := roots.insert ty
  for (_,sig) in env.signatures do
    roots := roots.insert sig.result
    for (_,ty) in sig.params do roots := roots.insert ty
  let named := (roots.toList.filter env.isLinear).map fun ty => (ty.spelling,ty)
  return named.mergeSort (fun a b => a.1 ≤ b.1)

/-- Allocate every generated physical name once for the compilation. A legal
    source or provider declaration can have exactly the emitter's preferred name. -/
def reserveCarriers (env : TypeEnv) (reserved : Std.HashSet String) : TypeEnv := Id.run do
  let mut used := reserved
  let mut names := env.privateCarriers
  let mut order := carrierRoots env
  while !order.isEmpty do
    let (spelling,ty) := order.head!
    order := order.tail!
    if let .result ok bad := ty then order := (ok.spelling,ok) :: (bad.spelling,bad) :: order
    if names.contains spelling || env.ownerTypes.contains spelling || env.isResource ty then continue
    if env.hasResident ty then continue
    let some base := suggestedCoreType env ty | continue
    let mut serial := 0
    let mut name := base
    while used.contains name || env.declared name || env.signatures.contains name do
      serial := serial+1
      name := base ++ "_" ++ toString serial
    names := names.insert spelling name
    used := used.insert name
  return {env with privateCarriers := names}

structure FailureExit where
  -- The innermost terminal runs first. A retained parameter must survive a trap.
  cleanup : Array Duty
  deriving Inhabited, Repr

/-- Resident returns copy their full typed value before releasing the loan. -/
abbrev residentReturnShape := copyableMatchResult

structure FunctionPlan where
  operands : OperandTemps := {}
  entries : SiteMap (List Duty) := {}
  failures : SiteMap FailureExit := {}
  residents : SiteMap ResidentSite := {}
  residentReturns : SiteMap ResidentReturnSite := {}
  profileViolation : Option Site := none
  deriving Inhabited

/-- Key plans by the same resolved name used for signatures and calls. -/
abbrev Plans := Std.HashMap String FunctionPlan

def sameState (a b : List Duty) := a == b

/-- This rule explicitly distinguishes open obligations from retained inputs. -/
def cleanupOrder (live : List Duty) : Array Duty :=
  (live.filter fun o => !o.retained).toArray

end Ownership
end Vive.Surface
