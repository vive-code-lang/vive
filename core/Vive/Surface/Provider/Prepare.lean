-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Errors
import Vive.Surface.Provider.Residents
import Vive.Surface.Provider.Signatures
import Vive.Surface.Host
import Vive.Surface.Operations.Duties
import Vive.Surface.Ownership.Carriers
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Layout

namespace Vive.Surface.Provider

/-- Owning variants bind only in their defining module. Public Source-only
    contracts use explicit targets; their owners must have matching visibility. -/
private def localVariant (decls : Sites) (path : String) (env : TypeEnv) (d : Decl)
    (sig : FunctionType) : Bool := Id.run do
  let local? := fun (ty : Ty) => (decls[ty.spelling]?).bind fun (file,decl) =>
    if path == file then some decl else none
  let some result := local? sig.result | return false
  unless result.value matches .sum _ do return false
  if d.isPublic && !result.isPublic then return false
  let visible := fun (ty : Ty) => !env.isResource ty || (local? ty).any fun decl =>
    decl.isPublic == result.isPublic && (decl.value matches .resource (some _))
  return sig.params.all (visible ·.2) && (env.alternatives sig.result).all (·.2.all visible)

private def hostSite (decl : Decl) (param : String) : Token := Id.run do
  let .function fn := decl.value | return decl.name
  let some arg := fn.params.find? (·.name.text == param) | return decl.name
  let some (.host tag) := arg.type | return arg.name
  return tag

private def hostSchemas (c : Catalog) (env : TypeEnv) (decls : Sites)
    (entry : String × ParsedModule) : Except String Host.Schemas := do
  let mut schemas := {}
  for (name,sig) in env.signatures do
    for (param,ty) in sig.params do
      let .host root := ty | continue
      let checked := if c.access.hosts then Host.collect c schemas root
        else .error "explicit host types require a checked Source host provider"
      match checked with
      | .ok more => schemas := more
      | .error why =>
        let (path,site) := (decls[name]?.map fun (p,d) => (p,hostSite d param)).getD (entry.1,entry.2.name)
        failAt path site.toSite (if c.access.hosts then "S_TYPE" else "S_LIBRARY") why
  return schemas

/-- Bind providers before checking bodies. Package imports and operation targets may
    supply ordinary signatures separately via the caller's exclusions. -/
def prepare (c : Catalog) (sources : Array (String × ParsedModule)) (env : TypeEnv)
    (exclude : Std.HashSet String := {}) : Except String (TypeEnv × Plans) := do
  let mut decls : Sites := {}
  for (path,m) in sources do
    for d in m.declarations do decls := decls.insert d.name.text (path,d)
  let (env,residents) <- prepareResidents c sources env decls
  let operations := {env with resources := env.resources.filter (fun name _ => !env.residents.contains name)}
  let duties <- Operations.prepareDuties (some c) sources operations
  let mut explicitResources : Std.HashSet String := {}
  for (resource,drop?) in env.resources do
    let some drop := drop? | continue
    let some (path,d) := decls[drop]? | continue
    let .function fn := d.value | continue
    let some sig := env.signatures[drop]? | continue
    if sig.params.size != 1 || sig.params[0]!.2 != .named resource || sig.modes[0]? != some .take then
      failAt path d.name.toSite "S_RESOURCE" "trap finalizer must consume only this owner on both exits"
    if fn.body matches .provider .. then explicitResources := explicitResources.insert resource
  let owners ← resourceTypes c env decls sources[0]! duties.carriers
  let schemas ← hostSchemas c env decls sources[0]!
  let env := {env with hosts := schemas.index, pendingRoots := duties.roots
                       ownerTypes := owners.fold (init := env.ownerTypes) fun m n t => m.insert n t.spelling}
  let mut carriers := env.ownerTypes
  let mut plans := residents.fold (init := duties.plans) fun found name plan => found.insert name plan
  for (path,m) in sources do
    for d in m.declarations do
      let .function fn := d.value | continue
      unless fn.body matches .signature | .provider .. do continue
      if exclude.contains d.name.text || plans.contains d.name.text then continue
      let some sig := env.signatures[d.name.text]? | failAt path d.name.toSite "S_SIGNATURE" "provider parameters and result must have explicit types"
      if fn.body matches .signature then
        let special := fun (t : Ty) => match t with | .named n => explicitResources.contains n | _ => false
        if sig.params.any (fun (_,t) => special t) || (env.alternatives sig.result).any (fun (_,ts) => ts.any special) then
          failAt path d.name.toSite "S_LIBRARY" "explicit instance resources require explicit operation targets"
      let plan ← bindSignature c env owners path d fn sig
      if let some v := plan.stored then
        if sources.size > 1 && plan.formals.any (fun f => f.entry && !f.ok && !f.err && !f.ty.isScalar) then
          unless localVariant decls path env d sig do
            failAt path d.name.toSite "S_LIBRARY" "a consuming variant provider requires same-module owner contracts of matching visibility"
        if v.arms.any (fun (_,fields) => fields.any (!·.isScalar)) then
          let result := sig.result.spelling
          let carrier := v.ty.spelling
          if let some prior := carriers[result]? then
            unless prior == carrier do
              failAt path d.name.toSite "S_LIBRARY"
                s!"'{result}' already uses Core variant '{prior}'. '{plan.callee}' returns '{carrier}'. Use the same variant for both providers."
          carriers := carriers.insert result carrier
      plans := plans.insert d.name.text plan
  let root := if sources.size > 1 then some sources[0]!.2.name.text else none
  let env := Ownership.reserveCarriers {env with ownerTypes := carriers}
    (Std.HashSet.ofList (c.nominals.keys ++ c.procedures.keys)) root
  return (env,plans)

/-- Without a provider, reject unbound prototypes and external host-view types at
    their authored sites. Package- and operation-provided names remain excluded. -/
def prepareModule (units : Array (String × ParsedModule)) (env : TypeEnv) (catalog : Option Catalog)
    (exclude : Std.HashSet String := {}) : Except String (TypeEnv × Plans) := do
  for (path,m) in units do
    for d in m.declarations do
      let .function fn := d.value | continue
      unless (fn.body matches .signature | .provider ..) && !exclude.contains d.name.text do continue
      if let some sig := env.signatures[d.name.text]? then
        if Layout.recordBearing env sig.result || sig.params.any (fun (_,t) => Layout.recordBearing env t) then
          failAt path d.name.toSite "S_UNSUPPORTED" "record-bearing provider declarations require a package interface"
        for ((_,t),i) in sig.params.zipIdx do
          if env.isOutcome t && !(env.alternatives t).any (·.2.any env.isResource) then
            failAt path fn.params[i]!.name.toSite "S_UNSUPPORTED" "copyable outcome inputs require a Surface body and value access"
  if let some c := catalog then return ← prepare c units env exclude
  for (path,m) in units do Ownership.checkOutcomes path m env
  discard <| Operations.prepareDuties none units env
  for (path,m) in units do
    for d in m.declarations do
      let .function f := d.value | continue
      if (f.body matches .provider ..) || ((f.body matches .signature) && !exclude.contains d.name.text) then
        required path d.name.toSite "private Core prototypes require a checked provider"
      for param in f.params do
        if (param.type matches some (.host _)) then
          required path param.name.toSite "host parameters require a checked provider"
  return (env,{})

end Vive.Surface.Provider
