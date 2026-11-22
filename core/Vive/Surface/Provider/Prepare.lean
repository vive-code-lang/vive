-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider
import Vive.Surface.Resident.Syntax
import Vive.Surface.Host
import Vive.Surface.Operations.Duties
import Vive.Surface.Ownership.Model
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Layout

namespace Vive.Surface.Provider

abbrev Owners := Std.HashMap String Core.Ty
abbrev Plans := Std.HashMap String CallPlan

private def physical (env : TypeEnv) (owners : Owners) (t : Ty) : Except String Core.Ty := do
  if env.isScalar t then return .word
  match t with
  | .view .bytes => return .bytes
  | .view .mutableBytes => return .mutbytes
  | .view .words => return .span
  | .host n => return .host (.record n)
  | .named n =>
    if let some ty := owners[n]? then return ty
    throw s!"unsupported provider value type '{t}'"
  | _ => throw s!"unsupported provider value type '{t}'"

private def singleton (env : TypeEnv) (ts : Array Ty) : Option Nat := do
  let #[t] := ts | none
  let d ← env.domain t
  guard (d.lower == d.upper)
  return (d.lower % (2^64)).toNat

private def target (d : Decl) (body : FunctionBody) : Except String (String × Array Core.Ty) := do
  match body with
  | .provider name args =>
    unless args.all (·.text == "word") do throw "explicit provider instances require word type arguments"
    return (name.text,Array.replicate args.size .word)
  | _ => return ((d.name.text.splitOn ".").getLastD d.name.text,#[])

private def ownerType (c : Catalog) (t : Core.Ty) : Except String Core.Ty := do
  match t with
  | .buf .word => return t
  | .named name args =>
    let n ← c.findNominal name
    unless !n.hostOwned && !n.constructible && n.anchor.isNone && n.pairedRoots?.isNone &&
        args.length == n.params.length && args.all (· == .word) do
      throw s!"{name}: expected an opaque closed ordinary Core nominal"
    return t
  | _ => throw s!"'{t.spelling}' is not a supported closed owner"

private def ordinaryOwner (c : Catalog) (n : String) := ownerType c (.named n [])

private def resourceTypes (c : Catalog) (env : TypeEnv) (decls : Std.HashMap String Decl) (seed : Owners := {}) :
    Except String Owners := do
  let mut owners := seed
  for (name, drop?) in env.resources do
    if env.residents.contains name || owners.contains name then continue
    if let some drop := drop? then
      if let some decl := decls[drop]? then
        if let .function fn := decl.value then
          if fn.body matches .provider .. then
            let (targetName,types) ← target decl fn.body
            let (_,p) ← c.select targetName types
            let [f] := p.formals.filter (·.entry) | throw s!"{targetName}: finalizer must have one live owner"
            unless !f.ok && !f.err && !hasLoan f do throw s!"{targetName}: finalizer must consume its owner on both exits"
            owners := owners.insert name (← ownerType c f.ty)
            continue
    -- A Source-only resource need not be exported by the provider.
    let physicalName := (name.splitOn ".").getLastD name
    if c.nominals.contains physicalName || c.nominalErrors.contains physicalName then
      owners := owners.insert name (← ordinaryOwner c physicalName)
  return owners

private def exitsOf (env : TypeEnv) (t : Ty) : Except String (Array Ty × Array Ty) := do
  let arms := env.alternatives t
  let some (_,ok) := arms.find? (·.1 == "Ok") | throw "Source result needs an Ok constructor"
  let some (_,err) := arms.find? (·.1 == "Err") | throw "Source result needs an Err constructor"
  unless arms.size == 2 do throw "a pair of Core exits requires exactly Ok and Err"
  return (ok,err)

/-- A resource view opens one immutable reference for this call only. The
    checked reference type grants no owning output or writable buffer access. -/
private def bindOwnerView (c : Catalog) (callee : String) (p : Procedure) (env : TypeEnv)
    (owners : Owners) (sig : FunctionType) : Except String CallPlan := do
  let #[((_,resource),resourceAt)] := sig.params.zipIdx.filter (fun item => env.isResource item.1.2)
    | throw s!"{callee}: a resource view requires one ordinary finalized resource"
  unless sig.modes.size == sig.params.size && sig.modes[resourceAt]? == some .view &&
      (env.resources[resource.spelling]?).any Option.isSome do
    throw s!"{callee}: a resource view requires one ordinary finalized resource"
  for ((_,ty),i) in sig.params.zipIdx do
    if i != resourceAt then
      unless env.isScalar ty && sig.modes[i]? == some .value do
        throw s!"{callee}: resource view extras require scalar value inputs"
  let carrier <- physical env owners resource
  let _ <- ownerType c carrier
  let .result good bad := sig.result | throw s!"{callee}: resource views require a scalar Result"
  unless env.isScalar good && env.isScalar bad do
    throw s!"{callee}: resource view results must be scalar"
  let fs := p.formals.toArray
  unless fs.all (fun f => !hasLoan f && (if f.entry then
      (f.ty == .ref carrier || f.ty == .word) && f.ok && f.err
    else f.ty == .word && (f.ok || f.err))) do
    throw s!"{callee}: resource views require retained reference/word inputs and vacant word results"
  let #[reference] := fs.filter (fun f => f.entry && f.ty == .ref carrier)
    | throw s!"{callee}: resource views require exactly one incoming reference"
  let args := sig.params.zipIdx.map fun ((name,_),i) =>
    if i == resourceAt then (reference.name,.ref carrier) else (name,Core.Ty.word)
  let indices <- matchInputs callee fs args
  let some referenceAt := indices[resourceAt]?
    | throw s!"{callee}: resource view input mapping is incomplete"
  let edge := fun (success : Bool) (ty : Ty) => do
    let outputs := fs.zipIdx.filterMap fun (f,i) =>
      if !f.entry && (if success then f.ok else f.err) then some i else none
    if outputs.size == 1 then return ({outputs} : EdgePlan)
    if outputs.isEmpty then
      if let some value := singleton env #[ty] then return ({singleton := some value} : EdgePlan)
    throw s!"{callee}: resource view exit requires one word or a declared singleton"
  let ok <- edge true good
  let err <- edge false bad
  return {callee,formals := fs,inputs := indices,ownerViews := #[referenceAt],ok,err}

/-- Build the ownership-aware mapping of a checked frame, including acquisition, ordinary
    read/take and transitions returning either a new owner or the original on refusal. -/
private def bindOwned (c : Catalog) (callee : String) (p : Procedure) (env : TypeEnv)
    (owners : Owners) (sig : FunctionType) (fn : FunctionDecl) (explicit retainedPair : Bool) :
    Except String CallPlan := do
  if sig.params.zip sig.modes |>.any (fun ((_,ty),mode) => env.isResource ty && mode == .view) then
    return <- bindOwnerView c callee p env owners sig
  let fs := p.formals.toArray
  unless fs.all (!hasLoan ·) do throw s!"{callee}: ordinary owners cannot carry a loan dependency"
  if retainedPair then
    unless fs.size == 2 && fs.all (fun f => f.entry && f.ok && f.err && f.ty == .buf .word) do
      throw s!"{callee}: two-owner calls require exactly two retained word-buffer formals"
  let mut ownedInputs := #[]
  let mut wordViews : Array Nat := #[]
  let mut args : Array (String × Core.Ty) := #[]
  for ((n,t),i) in sig.params.zipIdx do
    let carrier ← physical env owners t
    if env.isResource t then
      let candidates := fs.filter fun f => f.entry && f.ty == carrier && (!retainedPair || f.name == n)
      let #[f] := candidates | throw s!"{callee}: expected one incoming {carrier.spelling}"
      let mode := sig.modes[i]?.getD .value
      unless mode == .take || (mode == .edit && f.ok && f.err) do throw s!"{callee}: inconsistent owner access"
      ownedInputs := ownedInputs.push (f,mode)
      args := args.push (f.name,carrier)
    else
      unless carrier == .word do throw s!"{callee}: owner operations take scalar arguments"
      match fs.findIdx? (fun f => f.entry && f.name == n && f.ty == .ref .word) with
      | some at_idx =>
        -- A copied scalar value may satisfy one loan-free retained ref<word>
        -- entry formal of an explicit provider operation: the emitter copies
        -- the value into a call-scoped home, opens the reference around the
        -- invocation, and closes reference and home on both edges.
        let some f := fs[at_idx]? | throw s!"{callee}: reference formal missing"
        unless f.ok && f.err && !hasLoan f do
          throw s!"{callee}: scalar reference input '{n}' must be retained on both exits without a loan dependency"
        unless (sig.modes[i]?.getD .value) == .value do
          throw s!"{callee}: scalar reference input '{n}' must be a copied value argument"
        unless fn.body matches .provider .. do
          throw s!"{callee}: scalar reference inputs require an explicit provider declaration"
        unless sig.params.size == 2 do
          throw s!"{callee}: scalar reference inputs require one edit owner and one copied value"
        unless sig.params.zip sig.modes |>.any (fun ((_,ty),mode) =>
            env.isResource ty && mode == .edit) do
          throw s!"{callee}: scalar reference inputs require an edit owner"
        unless wordViews.isEmpty do
          throw s!"{callee}: at most one scalar reference input"
        args := args.push (n, .ref .word)
        wordViews := wordViews.push at_idx
      | none => args := args.push (n,carrier)
  if ownedInputs.size > 1 && !retainedPair then throw s!"{callee}: expected at most one incoming owner"
  let indices ← matchInputs callee fs args
  unless explicit || fs.all (fun f => !f.entry || f.ty != .word || (f.ok && f.err)) do
    throw s!"{callee}: scalar owner-operation inputs must be retained"
  let (okTs,errTs) ← exitsOf env sig.result
  let oneEdge := fun (success : Bool) (ts : Array Ty) => do
    let on := fun (f : Formal) => if success then f.ok else f.err
    let wordOuts := fs.zipIdx.filterMap fun (f,i) => if !f.entry && on f && f.ty == .word then some i else none
    let ownerOuts := fs.zipIdx.filterMap fun (f,i) =>
      if f.ty != .word && on f && !wordViews.contains i &&
          !(ownedInputs.any fun (g,mode) => g.name == f.name && mode == .edit) then some i else none
    if ownedInputs.isEmpty && success && ts.size == 1 && ts.any env.isResource && ownerOuts.size == 1 && wordOuts.size ≤ 1 then
      let ty ← physical env owners ts[0]!
      unless (fs[ownerOuts[0]!]?).any (·.ty == ty) do throw s!"{callee}: incorrect returned owner carrier"
      pure ({outputs := ownerOuts} : EdgePlan)
    else if ownerOuts.size == 1 && wordOuts.isEmpty && ts.size == 2 &&
        (ts.filter env.isResource).size == 1 && (singleton env (ts.filter (!env.isResource ·))).isSome then
      let ty ← physical env owners (ts.filter env.isResource)[0]!
      unless (fs[ownerOuts[0]!]?).any (·.ty == ty) do throw s!"{callee}: incorrect returned owner carrier"
      pure ({outputs := ownerOuts, singleton := singleton env (ts.filter (!env.isResource ·))} : EdgePlan)
    else if ts.isEmpty && wordOuts.isEmpty && ownerOuts.isEmpty then pure ({} : EdgePlan)
    else if ts.size == 1 && wordOuts.isEmpty && ownerOuts.isEmpty && (singleton env ts).isSome then
      pure ({singleton := singleton env ts} : EdgePlan)
    else do
      unless wordOuts.size + ownerOuts.size == ts.size do throw s!"{callee}: wrong exit arity for {sig.result}"
      let mut wi := 0; let mut oi := 0; let mut outputs := #[]
      for t in ts do
        let ty ← physical env owners t
        let k ← if ty == .word then do
          let some k := wordOuts[wi]? | throw s!"{callee}: missing word output"
          wi := wi+1; pure k
        else do
          let some k := ownerOuts[oi]? | throw s!"{callee}: missing owner output"
          oi := oi+1; pure k
        unless (fs[k]?).any (·.ty == ty) do throw s!"{callee}: incorrect exit carrier for {t}"
        outputs := outputs.push k
      pure ({outputs} : EdgePlan)
  return {callee,formals := fs,inputs := indices,wordViews,ok := ← oneEdge true okTs,err := ← oneEdge false errTs}

private def bindSignature (c : Catalog) (env : TypeEnv) (owners : Owners) (d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) : Except String CallPlan := do
  if d.isPublic && !((fn.body matches .provider ..) &&
      (sig.params.any (env.isResource ·.2) || (env.alternatives sig.result).any (fun (_,ts) => ts.any env.isResource))) then
    throw "Core providers are selected by private Source prototypes"
  if (sig.result matches .result ..) && sig.params.any (fun (_,t) => t == .view .bytes || t == .view .words || (t matches .host _)) then
    throw "read-only provider prototypes require a named Ok/Err sum"
  let (name,types) ← target d fn.body
  let (callee,p) ← c.select name types
  let mem := sig.params.any (fun (_,t) => t matches .view _ | .host _)
  if sig.params.any (·.2 == .view .bytes) && !c.access.bytes then throw "byte views require the internal provider option"
  if sig.params.any (·.2 == .view .mutableBytes) && !c.access.mutableBytes then throw "mutable bytes require normal Source provider bindings"
  if sig.params.any (·.2 == .view .words) && !c.access.spans then throw "word spans require the Source span binding option"
  if sig.params.any (fun (_,t) => t matches .host _) && !c.access.hosts then throw "host records require the Source host binding option"
  if mem && !c.access.outcomes then throw "structured word outcomes require the internal provider option"
  let args ← sig.params.mapM fun (n,t) => do pure (n,← physical env owners t)
  let vacant := p.formals.filter (!·.entry)
  let arms := env.alternatives sig.result
  if let [result] := vacant then
    if let .named nominal _ := result.ty then
      if (c.nominals[nominal]?).any (!·.alternatives.isEmpty) then
        let actualArms ← arms.mapM fun (k,ts) => do pure (k,← ts.mapM (physical env owners))
        if let some (_,owner) := sig.params.find? (env.isResource ·.2) then
          unless arms.any (fun (_,ts) => ts.any env.isResource) do throw "consumed case inputs require an owner-bearing variant result"
          let carrier ← physical env owners owner
          let [f] := p.formals.filter fun f => f.entry && f.ty == carrier | throw "expected one consumed variant owner"
          let mut mapped := #[]
          for ((n,ty),i) in args.zipIdx do
            if ty == carrier then
              unless sig.modes[i]? == some .take && !f.ok && !f.err && !hasLoan f do throw "variant input must be consumed on both exits"
              mapped := mapped.push (f.name,ty)
            else mapped := mapped.push (n,ty)
          let indices ← matchInputs callee p.formals.toArray mapped
          unless p.formals.all (fun f => !f.entry || f.ty == carrier || (f.ty == .word && f.ok && f.err && !hasLoan f)) do
            throw "variant provider must retain scalar inputs"
          return {callee,formals := p.formals.toArray,inputs := indices,stored := some (← storedVariant c p actualArms)}
        return ← bindCall c name types args (.variant actualArms)
  if sig.params.any (env.isResource ·.2) || arms.any (fun (_,ts) => ts.any env.isResource) then
    return <- bindOwned c callee p env owners sig fn (fn.body matches .provider ..)
      (Ownership.Signatures.retainedPairHeader env d fn sig)
  let (ok,err) ← exitsOf env sig.result
  unless (ok ++ err).all env.isScalar do throw "provider outputs require scalar payloads"
  if !(sig.result matches .result ..) && !c.access.outcomes then throw "structured word outcomes require the internal provider option"
  let shape := if (sig.result matches .result ..) && !args.any (·.2 != .word) then
    ResultShape.single (singleton env ok) (singleton env err)
    else .words ok.size err.size
  bindCall c name types args shape

/-- Establish private raw roles separately, never through ordinary ownerType. -/
private def prepareResidents (c : Catalog) (sources : Array (Prod String ParsedModule))
    (env : TypeEnv) (decls : Std.HashMap String Decl) : Except String (Prod TypeEnv Plans) := do
  let candidates := sources.flatMap fun (_,m) => m.declarations.filter (Resident.candidateRole m.declarations)
  if candidates.isEmpty then return (env,{})
  let ordinary := {env with resources := env.resources.filter (fun _ finalizer => finalizer.isSome)}
  let owners <- (resourceTypes c ordinary decls).mapError fun why =>
    s!"{sources[0]!.1}:{sources[0]!.2.name.line}:{sources[0]!.2.name.column}: S_LIBRARY: {why}"
  let mut types := env
  let mut plans : Plans := {}
  for role in candidates do
    for (path,m) in sources do
      for d in m.declarations do
        let .function fn := d.value | continue
        let some sig := env.signatures[d.name.text]? | continue
        let .result (.named good) bad := sig.result | continue
        if good != role.name.text then continue
        let fail := fun (why : String) => failAt (α := Unit) path d.name.toSite "S_LIBRARY" why
        let diagnostic := fun why => s!"{path}:{d.name.line}:{d.name.column}: S_LIBRARY: {why}"
        unless !d.isPublic && !env.isScalar (.named good) && (fn.body matches .provider ..) &&
            fn.typeParameters.isEmpty && fn.effects.isNone && sig.params.size == fn.params.size do
          fail "resident producers require one private explicit provider prototype"
        let #[((_,parent),sourceIndex)] := sig.params.zipIdx.filter (fun ((_,ty),_) => env.isResource ty)
          | failAt path d.name.toSite "S_LIBRARY" "resident producer requires one ordinary Source parent"
        unless (env.resources[parent.spelling]?).any Option.isSome && sig.modes[sourceIndex]? == some .view do
          fail "resident parent requires an ordinary finalized Source view"
        for ((_,ty),i) in sig.params.zipIdx do
          if i != sourceIndex then
            unless env.isScalar ty && sig.modes[i]? == some .value do fail "resident extras require scalar values"
        let carrier <- (physical env owners parent).mapError diagnostic
        let _ <- (ownerType c carrier).mapError diagnostic
        let (targetName,args) <- (target d fn.body).mapError diagnostic
        let (callee,procedure) <- (c.select targetName args).mapError diagnostic
        unless procedure.requirements.isEmpty do fail "resident producer requires no protocol authority"
        let fs := procedure.formals.toArray
        let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
          | failAt path d.name.toSite "S_LIBRARY" "resident producer requires one exact incoming reference"
        let #[(item,itemAt)] := fs.zipIdx.filter (fun (f,_) => !f.entry)
          | failAt path d.name.toSite "S_LIBRARY" "resident producer requires one fresh output"
        unless item.ty == .ref .word && item.ok && !item.err && item.loanFrom == some reference.name &&
            item.loanFromAny?.isNone && item.pairedFrom?.isNone do
          fail "resident output requires one fresh success-only ref<word> of the exact parent"
        let wordReferences := fs.zipIdx.filter (fun (formal,_) => formal.entry && formal.ty == .ref .word)
        unless wordReferences.size <= 1 do fail "resident producers admit one scalar word reference input"
        unless fs.all (fun f => !f.entry || (f.ok && f.err && !hasLoan f &&
            (f.ty == .ref carrier || f.ty == .word || f.ty == .ref .word))) do
          fail "resident inputs must be retained references and words"
        let mut actuals : Array (Prod String Core.Ty) := #[]
        let mut wordViews : Array Nat := #[]
        for ((name,ty),i) in sig.params.zipIdx do
          if i == sourceIndex then actuals := actuals.push (reference.name,.ref carrier)
          else if let some (formal,physicalIndex) := wordReferences.find? (fun (formal,_) => formal.name == name) then
            unless (env.domain ty).isSome && sig.modes[i]? == some .value &&
                fn.params[i]?.any (fun parameter => parameter.type.isSome) do
              fail "resident word references require an explicit numeric value parameter"
            actuals := actuals.push (name,formal.ty)
            wordViews := wordViews.push physicalIndex
          else actuals := actuals.push (name,.word)
        let some refused := singleton env #[bad] | failAt path d.name.toSite "S_LIBRARY" "resident refusal requires a singleton"
        let mapping <- (matchInputs callee fs actuals).mapError diagnostic
        if types.residents.contains good then fail "a resident role requires exactly one producer"
        let roleInfo := ResidentRole.mk parent d.name.text sourceIndex
        types := {types with residents := types.residents.insert good roleInfo, residentProducers := types.residentProducers.insert d.name.text good}
        let referenceInfo := ResidentPlan.mk good sourceIndex referenceAt itemAt
        plans := plans.insert d.name.text {callee,formals := fs,inputs := mapping,ownerViews := #[referenceAt],wordViews,resident := some referenceInfo,ok := {outputs := #[itemAt]},err := {singleton := some refused}}
    unless types.residents.contains role.name.text do
      failAt sources[0]!.1 role.name.toSite "S_LIBRARY" "resident role lacks a checked producer"
  let contains := fun (ty : Ty) => types.residents.contains ty.spelling ||
    (types.alternatives ty).any (fun (_,fields) => fields.any (fun f => types.residents.contains f.spelling))
  for (path,m) in sources do
    for d in m.declarations do
      match d.value with
      | .record fields =>
        if fields.any (fun (_,r) => contains (types.resolve r)) then
          failAt path d.name.toSite "S_RESOURCE" "resident roles cannot be stored in records"
      | .sum variants =>
        if variants.any (fun (_,fields) => fields.any (fun r => contains (types.resolve r))) then
          failAt path d.name.toSite "S_RESOURCE" "resident roles cannot be stored in outcomes"
      | .function _ =>
        if let some sig := types.signatures[d.name.text]? then
          if sig.params.any (fun (_,t) => contains t) || (contains sig.result && !plans.contains d.name.text) then
            failAt path d.name.toSite "S_RESOURCE" "resident roles require a direct matched producer and cannot cross function boundaries"
      | _ => pure ()
  return (types,plans)

/-- Owning variants bind only in their defining module. Public Source-only
    contracts use explicit targets; their owners must have matching visibility. -/
private def localVariant (m : ParsedModule) (env : TypeEnv) (d : Decl)
    (sig : FunctionType) : Bool := Id.run do
  let some result := m.declarations.find? (·.name.text == sig.result.spelling) | return false
  unless result.value matches .sum _ do return false
  if d.isPublic && !result.isPublic then return false
  let types := (sig.params.map (·.2)) ++ ((env.alternatives sig.result).flatMap (·.2))
  return (types.filter env.isResource).all fun t =>
    m.declarations.any fun decl => decl.name.text == t.spelling && decl.isPublic == result.isPublic &&
      (decl.value matches .resource (some _))

/-- Bind providers before checking bodies. Package imports and operation targets may
    supply ordinary signatures separately via the caller's exclusions. -/
def prepare (c : Catalog) (sources : Array (String × ParsedModule)) (env : TypeEnv)
    (exclude : Std.HashSet String := {}) : Except String (TypeEnv × Plans) := do
  let mut decls := {}
  let mut roots := #[]
  for (_,m) in sources do
    for d in m.declarations do decls := decls.insert d.name.text d
  for (_,sig) in env.signatures do
    for (_,t) in sig.params do if let .host n := t then roots := roots.push n
  let (env,residents) <- prepareResidents c sources env decls
  let operations := {env with resources := env.resources.filter (fun name _ => !env.residents.contains name)}
  let duties <- Operations.prepareDuties (some c) sources operations
  let mut explicitResources : Std.HashSet String := {}
  for (resource,drop?) in env.resources do
    let some drop := drop? | continue
    let some d := decls[drop]? | continue
    let .function fn := d.value | continue
    let path := (sources.find? (fun (_,m) => m.declarations.any (·.name.text == resource))).map (·.1)
    let some sig := env.signatures[drop]? | continue
    if sig.params.size != 1 || sig.params[0]!.2 != .named resource || sig.modes[0]? != some .take then
      failAt (path.getD "<source>") d.name.toSite "S_RESOURCE" "trap finalizer must consume only this owner on both exits"
    if fn.body matches .provider .. then explicitResources := explicitResources.insert resource
  let owners ← (resourceTypes c env decls duties.carriers).mapError fun why =>
    let head := sources[0]!
    s!"{head.1}:{head.2.name.line}:{head.2.name.column}: S_LIBRARY: {why}"
  if !roots.isEmpty && !c.access.hosts then
    let head := sources[0]!
    failAt head.1 head.2.name.toSite "S_LIBRARY" "explicit host types require a checked Source host provider"
  let schemas ← (Host.schemas c roots).mapError fun why =>
    let head := sources[0]!
    s!"{head.1}:{head.2.name.line}:{head.2.name.column}: S_TYPE: {why}"
  let env := {env with hosts := schemas, pendingRoots := duties.roots
                       ownerTypes := owners.fold (init := env.ownerTypes) fun m n t => m.insert n t.spelling}
  let mut plans := residents.fold (init := duties.plans) fun found name plan => found.insert name plan
  for (path,m) in sources do
    for d in m.declarations do
      let .function fn := d.value | continue
      unless fn.body matches .signature | .provider .. do continue
      if exclude.contains d.name.text || plans.contains d.name.text then continue
      let some sig := env.signatures[d.name.text]? | failAt path d.name.toSite "S_SIGNATURE" "provider parameters and result must have explicit types"
      unless Ownership.Signatures.retainedPairHeader env d fn sig do
        Ownership.Signatures.ordinaryInputs env path d.name sig.params
      if fn.body matches .signature then
        let special := fun (t : Ty) => match t with | .named n => explicitResources.contains n | _ => false
        if sig.params.any (fun (_,t) => special t) || (env.alternatives sig.result).any (fun (_,ts) => ts.any special) then
          failAt path d.name.toSite "S_LIBRARY" "explicit instance resources require explicit operation targets"
      let plan ← (bindSignature c env owners d fn sig).mapError fun msg =>
        s!"{path}:{d.name.line}:{d.name.column}: S_LIBRARY: {msg}"
      if sources.size > 1 && plan.stored.isSome && plan.formals.any (fun f => f.entry && !f.ok && !f.err && !f.ty.isScalar) then
        unless localVariant m env d sig do
          failAt path d.name.toSite "S_LIBRARY" "a consuming variant provider requires same-module owner contracts of matching visibility"
      plans := plans.insert d.name.text plan
  let mut carriers := env.ownerTypes
  for (name,p) in plans do
    if let some v := p.stored then
      if v.arms.any (fun (_,fields) => fields.any (!·.isScalar)) then
        if let some sig := env.signatures[name]? then carriers := carriers.insert sig.result.spelling v.ty.spelling
  let env := Ownership.reserveCarriers {env with ownerTypes := carriers} (Std.HashSet.ofList (c.nominals.keys ++ c.procedures.keys))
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
        failAt path d.name.toSite "S_LIBRARY" "private Core prototypes require a checked provider"
      for param in f.params do
        if (param.type matches some (.host _)) then
          failAt path param.name.toSite "S_LIBRARY" "host parameters require a checked provider"
  return (env,{})

end Vive.Surface.Provider
