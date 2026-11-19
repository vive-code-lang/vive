-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface.Ownership

/-- A bounded incoming named envelope has at most two fields and one ordinary
    finalizable resource per alternative. At least one alternative must own;
    empty/scalar-only arms do not make the potentially owning envelope copyable.
    This shape alone grants no provider identity or transfer authority. -/
def namedOwnerShape (env : TypeEnv) (ty : Ty) : Bool := Id.run do
  let .named n := ty | return false
  let some arms := env.sums[n]? | return false
  let ordinary := fun (t : Ty) => (env.resources[t.spelling]?).any Option.isSome
  return arms.any (fun (_,fields) => fields.any ordinary) && arms.all fun (_,fields) =>
    fields.size ≤ 2 && (fields.filter ordinary).size ≤ 1 &&
    fields.all (fun t => env.isScalar t || ordinary t)

/-- Only an already checked stored provider mapping selects this convention.
    Result/product carriers and generated lookalike layouts do not qualify. -/
def storedNamedOwner (env : TypeEnv) (ty : Ty) : Bool :=
  env.ownerTypes.contains ty.spelling && namedOwnerShape env ty

/-- A scoped failure can keep its primary error or replace it with a terminal's error.
    Explicitly consuming an owner removes its obligation under either policy. -/
inductive FailurePolicy where
  | keep | replace
  deriving Inhabited, Repr, BEq

/-- A call operand is identified within its checked function, independently of
    authored binding names and generated source-site ordinals. -/
abbrev OperandId := (Nat × Nat) × Nat

/-- Materialize only a checked direct stored-envelope call in a taking position.
    The original inner site remains the diagnostic and lowering origin. -/
structure OperandTemp where
  identity : OperandId
  source : Site
  ty : Ty
  producer : String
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

structure Model where
  types : TypeEnv
  products : Std.HashSet String := {}
  -- Variant payloads can refer to products, but stores never recursively contain
  -- themselves; only the selected alternative supplies the live duty.
  ownedSums : Std.HashSet String := {}
  finalizers : Std.HashMap String String := {}
  deriving Inhabited

def Model.linear (model : Model) : Ty → Bool
  | .named n => model.types.resources.contains n || model.products.contains n || model.ownedSums.contains n
  | .result good bad => model.linear good || model.linear bad
  | _ => false

def Model.pending (model : Model) (ty : Ty) : Bool := match ty with
  | .named n => model.types.resources[n]? == some none
  | _ => false

def Model.fields (model : Model) (ty : Ty) := model.types.fields ty

def Model.construct (model : Model) (name : String) : Option Ty :=
  if model.products.contains name then some (.named name) else none

def Model.infer (env : TypeEnv) : Model := Id.run do
  let mut products := {}
  let mut sums := {}
  let mut finalizers := {}
  for (n,finalizer) in env.resources.toList do
    if let some f := finalizer then finalizers := finalizers.insert n f
  for (n,fields) in env.records.toList do
    if fields.any fun f => env.isResource f.2 then products := products.insert n
  for (n,arms) in env.sums.toList do
    if arms.any fun a => a.2.any fun t => env.isResource t ||
        (match t with | .named k => products.contains k | _ => false) then
      sums := sums.insert n
  return { types := env, products, ownedSums := sums, finalizers }

/-- Two-exit resource calls transport the selected owner and at most one
    word. A checked provider's stored variant has its own typed physical frame. -/
def checkOutcomes (path : String) (m : ParsedModule) (types : TypeEnv) : Except String Unit := do
  for d in m.declarations do
    let .sum _ := d.value | continue
    if types.ownerTypes.contains d.name.text then continue
    let arms := types.alternatives (.named d.name.text)
    let owns (t : Ty) := types.isResource t || (types.fields t).any (fun f => types.isResource f.2)
    unless arms.any (fun a => a.2.any owns) do continue
    if arms.any (fun a => a.2.size > 2) then
      failAt path d.name.toSite "S_UNSUPPORTED" "owner outcomes admit at most one scalar beside the owner"
    if arms.size != 2 || !arms.all (fun a => ["Ok","Err"].contains a.1 && (a.2.filter types.isResource).size == 1) then
      failAt path d.name.toSite "S_RESOURCE" "owner outcomes require exactly one resource in each Ok/Err arm"

/-- Source-qualified names are legal Source input. The separator is escaped so two
    nominally distinct declarations cannot acquire the same private Core identity. -/
private def stamp (s : String) := s.replace "_" "_u" |>.replace "." "_d"

private def suggestedCoreType (env : TypeEnv) : Ty → Option String
  | .named n =>
    if env.isResource (.named n) then some (env.ownerTypes.getD n n)
    else if (env.fields (.named n)).any (fun f => env.isResource f.2) then some ("_surface_product_" ++ stamp n)
    else if (env.alternatives (.named n)).any (fun a => a.2.any (fun t => env.isResource t)) then
      some (env.ownerTypes.getD n ("_surface_variant_" ++ stamp n))
    else none
  | .result good bad => if (suggestedCoreType env good).isSome || (suggestedCoreType env bad).isSome then
      some ("_surface_result_" ++ stamp good.spelling ++ "__" ++ stamp bad.spelling) else none
  | _ => none

/-- Resource and stored variant types use a checked provider identity. Other
    linear carriers get a private identity chosen against the complete module. -/
def coreType? (env : TypeEnv) (ty : Ty) : Option String :=
  if env.residents.contains ty.spelling then some "ref<word>"
  else if env.hasResident ty then none
  else env.privateCarriers[ty.spelling]? <|> env.ownerTypes[ty.spelling]? <|> suggestedCoreType env ty

/-- Shape only: the ordinary layout pass supplies this finite scalar-leaf record.
    A structural word copy is not authority to use it at a resource site. -/
def copyableRecordShape (env : TypeEnv) (ty : Ty) : Bool :=
  env.isRecord ty && (coreType? env ty).isNone &&
    (env.recordWidths[ty.spelling]?).any (fun width => 0 < width && width ≤ 256)

/-- Match payload fields are scalar or validated scalar-leaf records. Real
    resource graphs require the existing exact-site ownership certification;
    mapping-only contexts grant no record permission. Outcomes remain excluded. -/
def copyableMatchField (env : TypeEnv) (ty : Ty) : Bool :=
  env.isScalar ty ||
    ((!env.resources.isEmpty || (env.ownerTypes.isEmpty && env.privateCarriers.isEmpty)) &&
      copyableRecordShape env ty)

/-- Structural tagged value only. Every field is a scalar or a validated
    scalar-leaf record; nested outcomes and physical owner carriers do not
    qualify. Shape alone cannot authorize a resource match site. -/
def copyableOutcomeShape (env : TypeEnv) (ty : Ty) : Bool := Id.run do
  unless env.isOutcome ty && (coreType? env ty).isNone do return false
  let variants := env.alternatives ty
  unless !variants.isEmpty && variants.all (fun arm => arm.2.all fun field =>
      env.isScalar field || copyableRecordShape env field) do return false
  let width := env.width ty
  return 0 < width && width <= 256

/-- Copyable result shape retains the global mapping fence without resources.
    A real resource graph additionally needs the mandatory exact-site typed
    certificate and its unchanged duty-state walk. No ABI/effect is granted. -/
def copyableMatchResult (env : TypeEnv) (ty : Ty) : Bool :=
  if copyableMatchField env ty then true
  else if !env.resources.isEmpty then
    copyableRecordShape env ty || copyableOutcomeShape env ty
  else env.ownerTypes.isEmpty && env.privateCarriers.isEmpty && copyableOutcomeShape env ty

/-- Allocate every generated physical name once for the compilation. A legal
    source or provider declaration can have exactly the emitter's preferred name. -/
def reserveCarriers (env : TypeEnv) (reserved : Std.HashSet String) : TypeEnv := Id.run do
  let mut used := reserved
  let mut names := env.privateCarriers
  let mut pending : List Ty := (env.records.keys ++ env.sums.keys).map Ty.named
  for (_,signature) in env.signatures do
    pending := signature.result :: (signature.params.toList.map (·.2) ++ pending)
  let mut order := pending.mergeSort (fun a b => a.spelling ≤ b.spelling)
  for name in env.domains.keys ++ env.resources.keys ++ env.records.keys ++ env.sums.keys ++ env.signatures.keys do
    used := used.insert name
  while !order.isEmpty do
    let ty := order.head!
    order := order.tail!
    if let .result ok bad := ty then order := ok :: bad :: order
    if names.contains ty.spelling || env.ownerTypes.contains ty.spelling || env.isResource ty then continue
    if env.hasResident ty then continue
    let some base := suggestedCoreType env ty | continue
    let mut serial := 0
    let mut name := base
    while used.contains name do serial := serial+1; name := base ++ "_" ++ toString serial
    names := names.insert ty.spelling name
    used := used.insert name
  return {env with privateCarriers := names}

/-- Derive resource shape from the declarations themselves, so incomplete inferred
    signatures do not hide owner uses before the typed front end is available. -/
def declarationTypes (m : ParsedModule) : TypeEnv := Id.run do
  let mut env : TypeEnv := {}
  for d in m.declarations do
    match d.value with
    | .domain lo hi => env := {env with domains := env.domains.insert d.name.text ⟨lo,hi⟩}
    | .resource close => env := {env with resources := env.resources.insert d.name.text (close.map (·.text))}
    | _ => pure ()
  for d in m.declarations do
    match d.value with
    | .record fields =>
      env := {env with records := env.records.insert d.name.text (fields.map fun (n,t) => (n.text,env.resolve t))}
    | .sum arms =>
      env := {env with sums := env.sums.insert d.name.text (arms.map fun (n,ts) => (n.text,ts.map env.resolve))}
    | .function f =>
      let params := f.params.map fun p => (p.name.text,(p.type.map env.resolve).getD (.named ""))
      let ty := (f.result.map env.resolve).getD (.named "")
      env := {env with signatures := env.signatures.insert d.name.text {params, result := ty, modes := f.params.map (·.mode)}}
    | _ => pure ()
  return env

structure FailureExit where
  -- The innermost terminal runs first. A retained parameter must survive a trap.
  cleanup : Array Duty
  deriving Inhabited, Repr

/-- Scalars, validated scalar-leaf records and flat scalar outcomes can be
    copied before a loan ends. Outcome record payloads remain excluded. -/
def residentReturnShape (env : TypeEnv) (ty : Ty) : Bool := Id.run do
  let scalar := fun t => env.isScalar t && !env.isResource t &&
    !env.isRecord t && !env.isOutcome t && !env.residents.contains t.spelling
  if scalar ty || copyableRecordShape env ty then return true
  unless env.isOutcome ty do return false
  let arms := env.alternatives ty
  return !arms.isEmpty && arms.all (fun (_,fields) => fields.all scalar)

structure FunctionPlan where
  operands : OperandTemps := {}
  entries : SiteMap (List Duty) := {}
  failures : SiteMap FailureExit := {}
  residents : SiteMap ResidentSite := {}
  residentReturns : SiteMap ResidentReturnSite := {}
  residentRoots : Std.HashSet String := {}
  profileViolation : Option Site := none
  deriving Inhabited

structure Plan where
  model : Model
  functions : Std.HashMap String FunctionPlan := {}
  deriving Inhabited

def sameState (a b : List Duty) := a == b

/-- This rule explicitly distinguishes open obligations from retained inputs. -/
def cleanupOrder (live : List Duty) : Array Duty :=
  (live.filter fun o => !o.retained).toArray

end Vive.Surface.Ownership
