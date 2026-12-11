-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Carriers
import Vive.Surface.Resident.Syntax

namespace Vive.Surface.Provider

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

/-- Establish raw resident roles separately, never through ordinary ownerType.
    Private word roles and public or private anchored roles both register here
    through their checked acquisitions; ordinary public resources stay outside. -/
def prepareResidents (c : Catalog) (sources : Array (Prod String ParsedModule))
    (env : TypeEnv) (decls : Std.HashMap String Decl) : Except String (Prod TypeEnv Plans) := do
  -- candidateAnchoredRole is a superset of candidateRole: it drops only the
  -- private-role and private-producer requirements. Collecting it admits the
  -- public anchored roles whose acquisition Resolve/Contracts already gated.
  let candidates := sources.flatMap fun (_,m) => m.declarations.filter (Resident.candidateAnchoredRole m.declarations)
  if candidates.isEmpty then return (env,{})
  let ordinary := {env with resources := env.resources.filter (fun _ finalizer => finalizer.isSome)}
  let owners <- (resourceTypes c ordinary decls).mapError fun why =>
    s!"{sources[0]!.1}:{sources[0]!.2.name.line}:{sources[0]!.2.name.column}: S_LIBRARY: {why}"
  let mut roles := env.residents
  let mut producers := env.residentProducers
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
        -- Probe the checked output formal before distinguishing anchored
        -- acquisitions from private word residents. The Source role has no
        -- type arguments; the selected Core output has the instantiated
        -- nominal (for example DequeIter<word> for the Source role Iter).
        let (callee,procedure) ← (c.target d fn.body).mapError diagnostic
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
          unless fn.body matches .provider .. do fail "anchored producers require an explicit provider target"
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
          if let some existing := roles[good]? then
            unless existing.kind == .anchored && existing.parent == parent && existing.parentInput == sourceIndex do
              fail "anchored role producers must share one parent view"
            unless existing.carrier == item.ty.spelling do
              fail "anchored role producers must share one exact Core carrier"
          let roleInfo := ResidentRole.mk parent sourceIndex item.ty.spelling .anchored
          roles := roles.insert good roleInfo
          producers := producers.insert d.name.text good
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
        if roles.contains good then fail "a resident role requires exactly one producer"
        let roleInfo := ResidentRole.mk parent sourceIndex item.ty.spelling .word
        roles := roles.insert good roleInfo
        producers := producers.insert d.name.text good
        let referenceInfo := ResidentPlan.mk good sourceIndex referenceAt itemAt
        plans := plans.insert d.name.text {callee,formals := fs,inputs := mapping,ownerViews := #[referenceAt],wordViews,resident := some referenceInfo,ok := {outputs := #[itemAt]},err := {singleton := some refused}}
    unless roles.contains role.name.text do
      -- A public role that never registered keeps the ordinary public raw-role
      -- refusal; a private candidate lacks its checked producer entirely.
      if role.isPublic then
        failAt sources[0]!.1 role.name.toSite "S_OPERATION" "view and duty declarations must be private"
      failAt sources[0]!.1 role.name.toSite "S_LIBRARY" "resident role lacks a checked producer"
  let types := {env with residents := roles,residentProducers := producers}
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
      let (callee,procedure) ← (c.target d fn.body).mapError diagnostic
      unless procedure.requirements.isEmpty do fail "anchored operations require no protocol authority"
      let fs := procedure.formals.toArray
      let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
        | failAt path d.name.toSite "S_LIBRARY" "anchored operations require one exact incoming parent reference"
      -- The Core formal's complete instantiated carrier must match the
      -- registered acquisition carrier exactly (for example
      -- DequeIter<word,word>), not just its nominal name.
      let #[(held,_)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty.spelling == role.carrier)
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
      let transportPlan : CallPlan := {callee,formals := fs,inputs := mapping,ownerViews := #[referenceAt],copiedWord,ok := {outputs := #[itemAt]},err := {singleton := some refused}}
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
      | .function fn =>
        if let some sig := types.signatures[d.name.text]? then
          if !plans.contains d.name.text && !(fn.body matches .statements _) &&
              (contains sig.result || sig.params.any (fun (_,t) => contains t)) then
            failAt path d.name.toSite "S_RESOURCE" "resident provider bindings require a checked producer or operation"
      | _ => pure ()
  return (types,plans)

end Vive.Surface.Provider
