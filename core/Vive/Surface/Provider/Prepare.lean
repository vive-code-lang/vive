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

/-- An anchored role carrier is a closed ordinary Core nominal whose Source
    anchor scopes the exact parent carrier through its reference view. Unlike
    word residents, several producers may open one anchored role. -/
private def anchoredCarrier (c : Catalog) (parent : Core.Ty) (t : Core.Ty) : Except String Unit := do
  let .named name args := t | throw s!"'{t.spelling}' is not a closed anchored role"
  let n ← c.findNominal name
  unless !n.resource && !n.hostOwned && !n.constructible && n.pairedRoots?.isNone &&
      n.alternatives.isEmpty && args.length == n.params.length && args.all (· == .word) do
    throw s!"{name}: anchored roles require a closed ordinary Core nominal"
  let bindings := n.params.zip args
  let some root := n.anchor | throw s!"{name}: anchored roles require a Source anchor"
  let some view := n.anchorView? | throw s!"{name}: anchored roles require a declared anchor view"
  unless root.subst bindings == parent && view.subst bindings == .ref parent do
    throw s!"{name}: anchored roles must scope the exact parent carrier"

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

/-- Match every owner to its typed Core input. A view requires a retained
    immutable reference. Edit retains the place and take accounts for any
    surviving input in the selected output projection. -/
private def bindOwned (callee : String) (p : Procedure) (env : TypeEnv)
    (owners : Owners) (sig : FunctionType) (explicit : Bool)
    (stored : Option StoredVariant := none) : Except String CallPlan := do
  let fs := p.formals.toArray
  unless fs.all (!hasLoan ·) do throw s!"{callee}: ordinary owners cannot carry a loan dependency"
  let mut ownerViews := #[]
  let mut wordViews := #[]
  let mut retained : Std.HashSet String := {}
  let mut args : Array (String × Core.Ty) := #[]
  for ((name,t),mode) in sig.params.zip sig.modes do
    let carrier ← physical env owners t
    if env.isResource t then
      let expected := if mode == .view then Core.Ty.ref carrier else carrier
      let candidates := fs.zipIdx.filter fun (f,_) => f.entry && f.ty == expected
      let some (f,index) := if candidates.size == 1 then candidates[0]? else candidates.find? (·.1.name == name)
        | throw s!"{callee}: expected an unambiguous incoming {expected.spelling} for '{name}'"
      if mode == .view then ownerViews := ownerViews.push index
      if mode != .take then
        unless (mode == .edit || mode == .view) && f.ok && f.err do throw s!"{callee}: inconsistent owner access"
        retained := retained.insert f.name
      args := args.push (f.name,expected)
    else if let some (f,idx) := fs.zipIdx.find? (fun (f,_) =>
        carrier == .word && f.entry && f.name == name && f.ty == .ref .word) then
      unless explicit && mode == .value && f.ok && f.err &&
          (sig.params.zip sig.modes).any (fun ((_,ty),access) => env.isResource ty && access != .take) do
        throw s!"{callee}: copied '{name}' requires a retained reference and owner"
      args := args.push (name,f.ty)
      wordViews := wordViews.push idx
      retained := retained.insert name
    else
      args := args.push (name,carrier)
      if carrier != .word then
        let some input := fs.find? (·.name == name) | throw s!"{callee}: missing borrowed input '{name}'"
        unless input.entry && input.ok && input.err && (!carrier.isHostBorrow || input.valueInput? == some true) do
          throw s!"{callee}: borrowed '{name}' must retain its declared access on both exits"
        retained := retained.insert name
  let indices ← matchInputs callee fs args
  unless explicit || fs.all (fun f => !f.entry || f.ty != .word || (f.ok && f.err)) do
    throw s!"{callee}: scalar owner-operation inputs must be retained"
  if let some result := stored then
    for f in fs do
      if f.entry && f.ty != .word && !retained.contains f.name && (f.ok || f.err) then
        throw s!"{callee}: variant input '{f.name}' must be consumed on both exits"
    return {callee, formals := fs, inputs := indices, ownerViews, wordViews, stored := some result}
  let (okTs,errTs) ← exitsOf env sig.result
  let oneEdge := fun (success : Bool) (ts : Array Ty) => do
    let on := fun (f : Formal) => if success then f.ok else f.err
    let wordOuts := fs.zipIdx.filterMap fun (f,i) => if !f.entry && on f && f.ty == .word then some i else none
    let ownerOuts := fs.zipIdx.filterMap fun (f,i) =>
      if f.ty != .word && on f && !retained.contains f.name then some i else none
    if !sig.params.any (env.isResource ·.2) && success && ts.size == 1 && ts.any env.isResource && ownerOuts.size == 1 && wordOuts.size ≤ 1 then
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
  return {callee,formals := fs,inputs := indices,ownerViews,wordViews,ok := ← oneEdge true okTs,err := ← oneEdge false errTs}

private def bindSignature (c : Catalog) (env : TypeEnv) (owners : Owners) (d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) : Except String CallPlan := do
  if d.isPublic && !((fn.body matches .provider ..) &&
      (sig.params.any (env.isResource ·.2) || (env.alternatives sig.result).any (fun (_,ts) => ts.any env.isResource))) then
    throw "Core providers are selected by private Source prototypes"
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
        if sig.params.any (env.isResource ·.2) then
          return ← bindOwned callee p env owners sig (fn.body matches .provider ..) (some (← storedVariant c p actualArms))
        return ← bindCall c name types args (.variant actualArms)
  if sig.params.any (env.isResource ·.2) || arms.any (fun (_,ts) => ts.any env.isResource) then
    return ← bindOwned callee p env owners sig (fn.body matches .provider ..)
  let (ok,err) ← exitsOf env sig.result
  unless (ok ++ err).all env.isScalar do throw "provider outputs require scalar payloads"
  if !(sig.result matches .result ..) && !c.access.outcomes then throw "structured word outcomes require the internal provider option"
  let shape := if sig.result matches .result .. then
    ResultShape.single (singleton env ok) (singleton env err)
    else .words ok.size err.size
  bindCall c name types args shape

/-- Establish raw resident roles separately, never through ordinary ownerType.
    Private word roles and public or private anchored roles both register here
    through their checked acquisitions; ordinary public resources stay outside. -/
private def prepareResidents (c : Catalog) (sources : Array (Prod String ParsedModule))
    (env : TypeEnv) (decls : Std.HashMap String Decl) : Except String (Prod TypeEnv Plans) := do
  -- candidateAnchoredRole is a superset of candidateRole: it drops only the
  -- private-role and private-producer requirements. Collecting it admits the
  -- public anchored roles whose acquisition Resolve/Contracts already gated.
  let candidates := sources.flatMap fun (_,m) => m.declarations.filter (Resident.candidateAnchoredRole m.declarations)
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
        let #[((_,parent),sourceIndex)] := sig.params.zipIdx.filter (fun ((_,ty),_) => env.isResource ty)
          | failAt path d.name.toSite "S_LIBRARY" "resident producer requires one ordinary Source parent"
        unless (env.resources[parent.spelling]?).any Option.isSome && sig.modes[sourceIndex]? == some .view do
          fail "resident parent requires an ordinary finalized Source view"
        for ((_,ty),i) in sig.params.zipIdx do
          if i != sourceIndex then
            unless env.isScalar ty && sig.modes[i]? == some .value do fail "resident extras require scalar values"
        let carrier <- (physical env owners parent).mapError diagnostic
        let _ <- (ownerType c carrier).mapError diagnostic
        -- Probe the producer's checked output formal: the acquisition targets a
        -- generic Core producer, so the Source role name carries no type
        -- arguments while the selected Core procedure returns the instantiated
        -- anchored nominal (for example DequeIter<word> for the Source role
        -- Iter). anchoredCarrier substitutes the nominal's parameters at the
        -- parent carrier. A failed selection falls through to the word path,
        -- which surfaces the same selection diagnostic.
        let (targetName,args) <- (target d fn.body).mapError diagnostic
        let (callee,procedure) <- (c.select targetName args).mapError diagnostic
        let fs := procedure.formals.toArray
        let #[(item,itemAt)] := fs.zipIdx.filter (fun (f,_) => !f.entry)
          | failAt path d.name.toSite "S_LIBRARY" "resident producer requires one fresh output"
        let anchored := match anchoredCarrier c carrier item.ty with
          | .ok _ => true | .error _ => false
        -- Only a checked anchored carrier registers a role. A public role
        -- without one stays an unregistered public raw role and keeps its
        -- ordinary refusal below; a private role falls through to the
        -- word-resident path.
        if anchored then
          let _ <- (anchoredCarrier c carrier item.ty).mapError diagnostic
          unless procedure.requirements.isEmpty do fail "anchored producers require no protocol authority"
          unless fs.all (fun f => !f.entry || (f.ok && f.err && !hasLoan f)) do
            fail "anchored producer inputs must be retained and loan-free on both exits"
          let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
            | failAt path d.name.toSite "S_LIBRARY" "anchored producers require one exact incoming parent reference"
          -- The registration key stays the Source role name; the carrier
          -- records the Core nominal's exact instantiated spelling.
          unless item.ok && !item.err && item.loanFrom == some reference.name &&
              item.loanFromAny?.isNone && item.pairedFrom?.isNone do
            fail "anchored outputs require one fresh success-only nominal loaned by the parent"
          let some refused := singleton env #[bad] | failAt path d.name.toSite "S_LIBRARY" "resident refusal requires a singleton"
          let mut actuals : Array (Prod String Core.Ty) := #[]
          for ((name,_),i) in sig.params.zipIdx do
            if i == sourceIndex then actuals := actuals.push (reference.name,.ref carrier)
            else actuals := actuals.push (name,.word)
          let mapping <- (matchInputs callee fs actuals).mapError diagnostic
          if let some existing := types.residents[good]? then
            unless existing.kind == .anchored && existing.parent == parent && existing.parentInput == sourceIndex do
              fail "anchored role producers must share one parent view"
            unless existing.carrier == item.ty.spelling do
              fail "anchored role producers must share one exact Core carrier"
          let roleInfo := ResidentRole.mk parent d.name.text sourceIndex item.ty.spelling .anchored
          types := {types with residents := types.residents.insert good roleInfo, residentProducers := types.residentProducers.insert d.name.text good}
          let referenceInfo := ResidentPlan.mk good sourceIndex referenceAt itemAt
          plans := plans.insert d.name.text {callee,formals := fs,inputs := mapping,ownerViews := #[referenceAt],wordViews := #[],resident := some referenceInfo,ok := {outputs := #[itemAt]},err := {singleton := some refused}}
          continue
        -- A public role whose acquisition is not an anchored carrier never
        -- registers; keep the ordinary public raw-role refusal at the role.
        if role.isPublic then continue
        unless !d.isPublic && !env.isScalar (.named good) && (fn.body matches .provider ..) &&
            fn.typeParameters.isEmpty && fn.effects.isNone && sig.params.size == fn.params.size do
          fail "resident producers require one private explicit provider prototype"
        unless procedure.requirements.isEmpty do fail "resident producer requires no protocol authority"
        let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
          | failAt path d.name.toSite "S_LIBRARY" "resident producer requires one exact incoming reference"
        unless item.ty == .ref .word && item.ok && !item.err && item.loanFrom == some reference.name &&
            item.loanFromAny?.isNone && item.pairedFrom?.isNone do
          fail "resident output requires one fresh success-only ref<word> of the exact parent"
        let wordReferences := fs.zipIdx.filter (fun (formal,_) => formal.entry && formal.ty == .ref .word)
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
        let roleInfo := ResidentRole.mk parent d.name.text sourceIndex item.ty.spelling .word
        types := {types with residents := types.residents.insert good roleInfo, residentProducers := types.residentProducers.insert d.name.text good}
        let referenceInfo := ResidentPlan.mk good sourceIndex referenceAt itemAt
        plans := plans.insert d.name.text {callee,formals := fs,inputs := mapping,ownerViews := #[referenceAt],wordViews,resident := some referenceInfo,ok := {outputs := #[itemAt]},err := {singleton := some refused}}
    unless types.residents.contains role.name.text do
      -- A public role that never registered keeps the ordinary public raw-role
      -- refusal; a private candidate lacks its checked producer entirely.
      if role.isPublic then
        failAt sources[0]!.1 role.name.toSite "S_OPERATION" "view and duty declarations must be private"
      failAt sources[0]!.1 role.name.toSite "S_LIBRARY" "resident role lacks a checked producer"
  -- Anchored operations bind after every acquisition: one view of the parent
  -- plus one edit of the resident transports exactly one fresh value out.
  for (path,m) in sources do
    for d in m.declarations do
      let .function fn := d.value | continue
      if plans.contains d.name.text then continue
      unless fn.body matches .provider .. do continue
      let some sig := types.signatures[d.name.text]? | continue
      let roleNames := sig.params.zipIdx.filterMap fun ((_,t),_) =>
        match t with
        | .named n => if types.residents[n]?.any (·.kind == .anchored) then some n else none
        | _ => none
      if roleNames.isEmpty then continue
      let fail := fun (why : String) => failAt (α := Unit) path d.name.toSite "S_LIBRARY" why
      let diagnostic := fun why => s!"{path}:{d.name.line}:{d.name.column}: S_LIBRARY: {why}"
      -- Publicity is gated by Resolve/Contracts like every other provider
      -- prototype over a resource; the anchored shape itself stays required.
      unless fn.typeParameters.isEmpty && fn.effects.isNone do
        fail "anchored operations require one explicit provider target"
      let #[roleName] := roleNames
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require exactly one anchored resident input"
      unless sig.params.size == 2 do
        fail "anchored operations require one parent view and one resident edit"
      let #[residentInput] := sig.params.zipIdx.filterMap fun ((_,t),i) =>
          match t with | .named n => if n == roleName then some i else none | _ => none
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require one anchored resident input"
      let #[parentInput] := sig.params.zipIdx.map (·.2) |>.filter (· != residentInput)
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require one parent view and one resident edit"
      let some (_,parentTy) := sig.params[parentInput]? | continue
      let some role := types.residents[roleName]? | continue
      unless parentTy == role.parent do fail "anchored operations require the role's exact parent view"
      unless sig.modes[parentInput]? == some .view do fail "anchored operations require a view of the parent"
      unless sig.modes[residentInput]? == some .edit do fail "anchored operations require edit access to the resident"
      let carrier <- (physical env owners parentTy).mapError diagnostic
      let (targetName,args) <- (target d fn.body).mapError diagnostic
      let (callee,procedure) <- (c.select targetName args).mapError diagnostic
      unless procedure.requirements.isEmpty do fail "anchored operations require no protocol authority"
      let fs := procedure.formals.toArray
      let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require one exact incoming parent reference"
      -- The Core formal names the registered carrier nominal (for example
      -- DequeIter), not the Source role spelling (Iter).
      let carrierName := (role.carrier.splitOn "<").head!
      let #[(held,heldAt)] := fs.zipIdx.filter (fun (f,_) => f.entry &&
          (match f.ty with | .named n _ => n == carrierName | _ => false))
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require one exact incoming resident"
      unless fs.all (fun f => !f.entry || (f.ok && f.err)) do
        fail "anchored operation inputs must be retained on both exits"
      unless !hasLoan reference do fail "anchored operations must retain the parent reference loan-free"
      unless held.loanFrom == some reference.name && held.loanFromAny?.isNone && held.pairedFrom?.isNone do
        fail "anchored operations must retain the resident on the parent reference"
      let #[(item,itemAt)] := fs.zipIdx.filter (fun (f,_) => !f.entry)
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require one fresh output"
      unless item.ok && !item.err do fail "anchored operations require one success-only output"
      let copiedWord <-
        if item.ty == .word then do
          unless !hasLoan item do fail "anchored word outputs must be loan-free"
          pure (some itemAt)
        else if item.ty == .ref .word then do
          unless item.loanFrom == some reference.name && item.loanFromAny?.isNone && item.pairedFrom?.isNone do
            fail "anchored ref<word> outputs must depend only on the parent reference"
          -- The parent-loaned element reference materializes its copied word
          -- and closes before any Source continuation.
          pure (some itemAt)
        else failAt path d.name.toSite "S_LIBRARY" "anchored operations require a loan-free word or a parent-loaned ref<word> output"
      let .result okPayload badPayload := sig.result
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require a Result outcome"
      unless env.isScalar okPayload do fail "anchored operations require one scalar value payload"
      let some refused := singleton env #[badPayload] | failAt path d.name.toSite "S_LIBRARY" "resident refusal requires a singleton"
      let mut actuals : Array (Prod String Core.Ty) := #[]
      for ((_,_),i) in sig.params.zipIdx do
        if i == parentInput then actuals := actuals.push (reference.name,.ref carrier)
        else actuals := actuals.push (held.name,held.ty)
      let mapping <- (matchInputs callee fs actuals).mapError diagnostic
      let operation : ResidentOperation := {role := roleName,parentInput,residentInput}
      types := {types with residentOperations := types.residentOperations.insert d.name.text operation}
      let transport := AnchoredOperationPlan.mk roleName parentInput residentInput referenceAt heldAt copiedWord
      let transportPlan : CallPlan := {callee,formals := fs,inputs := mapping,ownerViews := #[referenceAt],wordViews := #[],anchored := some transport,ok := {outputs := #[itemAt]},err := {singleton := some refused}}
      plans := plans.insert d.name.text transportPlan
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
          if !plans.contains d.name.text &&
              (sig.params.any (fun (_,t) => contains t) || contains sig.result) then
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
        if let some sig := env.signatures[name]? then
          if let some existing := carriers[sig.result.spelling]? then
            unless existing == v.ty.spelling do
              throw s!"S_LIBRARY: incompatible stored variants for '{sig.result.spelling}'"
          carriers := carriers.insert sig.result.spelling v.ty.spelling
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
