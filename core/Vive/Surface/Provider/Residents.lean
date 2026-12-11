-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Carriers
import Vive.Surface.Resident.Syntax

namespace Vive.Surface.Provider

private def lentBy (item parent : Formal) :=
  item.loanFrom == some parent.name && item.loanFromAny?.isNone && item.pairedFrom?.isNone

/-- Only an instantiated nominal anchored to this exact parent and its
    reference can give several acquisitions the same role. -/
private def anchored (c : Catalog) (parent item : Core.Ty) : Bool := Id.run do
  let .named name args := item | return false
  let .ok n := c.findNominal name | return false
  let some root := n.anchor | return false
  let some view := n.anchorView? | return false
  let bindings := n.params.zip args
  return !n.resource && !n.hostOwned && !n.constructible && n.pairedRoots?.isNone &&
    n.alternatives.isEmpty && args.length == n.params.length && args.all (· == .word) &&
    root.subst bindings == parent && view.subst bindings == .ref parent

private def refusal (env : TypeEnv) (bad : Ty) : Except String EdgePlan := do
  let some value := singleton env #[bad] | throw "resident refusal requires a singleton"
  return {singleton := some value}

/-- A producer opens a reference to its finalized parent and lends a fresh
    result. Only a private word resident can also borrow a scalar snapshot. -/
private def acquire (c : Catalog) (env : TypeEnv) (owners : Owners) (role d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) (bad : Ty) (previous : Option ResidentRole) :
    Except String (Option (ResidentRole × CallPlan)) := do
  let good := role.name.text
  let #[((_,parent),sourceIndex)] := sig.params.zipIdx.filter (fun ((_,ty),_) => env.isResource ty)
    | throw "resident producer requires one ordinary Source parent"
  unless (env.resources[parent.spelling]?).any Option.isSome && sig.modes[sourceIndex]? == some .view do
    throw "resident parent requires an ordinary finalized Source view"
  for ((_,ty),i) in sig.params.zipIdx do
    if i != sourceIndex && !(env.isScalar ty && sig.modes[i]? == some .value) then
      throw "resident extras require scalar values"
  let carrier ← physical env owners parent
  let (callee,procedure) ← c.target d fn.body
  let fs := procedure.formals.toArray
  let #[(item,itemAt)] := fs.zipIdx.filter (fun (f,_) => !f.entry)
    | throw "resident producer requires one fresh output"
  let isAnchor := anchored c carrier item.ty
  if isAnchor then
    unless fn.body matches .provider .. do throw "anchored producers require an explicit provider target"
    unless procedure.requirements.isEmpty do throw "anchored producers require no protocol authority"
    unless fs.all (fun f => !f.entry || (f.ok && f.err && !hasLoan f)) do
      throw "anchored producer inputs must be retained and loan-free on both exits"
  else
    -- A public raw role needs a checked anchor. Report its absence at the declaration.
    if role.isPublic then return none
    unless !d.isPublic && !env.isScalar (.named good) && (fn.body matches .provider ..) &&
        fn.typeParameters.isEmpty && fn.effects.isNone && sig.params.size == fn.params.size do
      throw "resident producers require one private explicit provider prototype"
    unless procedure.requirements.isEmpty do throw "resident producer requires no protocol authority"
  let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
    | throw (if isAnchor then "anchored producers require one exact incoming parent reference"
              else "resident producer requires one exact incoming reference")
  unless item.ok && !item.err && lentBy item reference && (isAnchor || item.ty == .ref .word) do
    throw (if isAnchor then "anchored outputs require one fresh success-only nominal loaned by the parent"
           else "resident output requires one fresh success-only ref<word> of the exact parent")
  if !isAnchor && !fs.all (fun f => !f.entry || (f.ok && f.err && !hasLoan f &&
      (f.ty == .ref carrier || f.ty == .word || f.ty == .ref .word))) then
    throw "resident inputs must be retained references and words"
  let wordReferences := if isAnchor then #[] else fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref .word)
  let mut actuals := #[]
  let mut wordViews := #[]
  for ((name,ty),i) in sig.params.zipIdx do
    if i == sourceIndex then actuals := actuals.push (reference.name,reference.ty)
    else if let some (formal,position) := wordReferences.find? (·.1.name == name) then
      unless (env.domain ty).isSome && fn.params[i]?.any (·.type.isSome) do
        throw "resident word references require an explicit numeric value parameter"
      actuals := actuals.push (name,formal.ty)
      wordViews := wordViews.push position
    else actuals := actuals.push (name,.word)
  let err ← refusal env bad
  let inputs ← matchInputs callee fs actuals
  if let some old := previous then
    unless isAnchor do throw "a resident role requires exactly one producer"
    unless old.kind == .anchored && old.parent == parent && old.parentInput == sourceIndex do
      throw "anchored role producers must share one parent view"
    unless old.carrier == item.ty.spelling do throw "anchored role producers must share one exact Core carrier"
  let info : ResidentRole := ⟨parent, sourceIndex, item.ty.spelling, if isAnchor then .anchored else .word⟩
  let plan : CallPlan := {
    callee, formals := fs, inputs, ownerViews := #[referenceAt], wordViews,
    resident := some ⟨good, sourceIndex, referenceAt, itemAt⟩, ok := {outputs := #[itemAt]}, err }
  return some (info,plan)

/-- An operation edits the anchored resident and borrows its parent. A
    returned element reference closes before the copied word is published. -/
private def operation? (c : Catalog) (env : TypeEnv) (owners : Owners) (d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) : Except String (Option CallPlan) := do
  let residents := sig.params.zipIdx.filterMap fun ((_,t),i) => do
    let .named n := t | none
    let role ← env.residents[n]?
    guard (role.kind == .anchored)
    return (i,role)
  if residents.isEmpty then return none
  unless fn.typeParameters.isEmpty && fn.effects.isNone do
    throw "anchored operations require one explicit provider target"
  let #[(residentInput,role)] := residents | throw "anchored operations require exactly one anchored resident input"
  unless sig.params.size == 2 do throw "anchored operations require one parent view and one resident edit"
  let parentInput := 1 - residentInput
  unless sig.params[parentInput]!.2 == role.parent do throw "anchored operations require the role's exact parent view"
  unless sig.modes[parentInput]? == some .view do throw "anchored operations require a view of the parent"
  unless sig.modes[residentInput]? == some .edit do throw "anchored operations require edit access to the resident"
  let carrier ← physical env owners role.parent
  let (callee,procedure) ← c.target d fn.body
  unless procedure.requirements.isEmpty do throw "anchored operations require no protocol authority"
  let fs := procedure.formals.toArray
  let #[(reference,referenceAt)] := fs.zipIdx.filter (fun (f,_) => f.entry && f.ty == .ref carrier)
    | throw "anchored operations require one exact incoming parent reference"
  let #[held] := fs.filter (fun f => f.entry && f.ty.spelling == role.carrier)
    | throw "anchored operations require one exact incoming resident"
  unless fs.all (fun f => !f.entry || (f.ok && f.err)) do throw "anchored operation inputs must be retained on both exits"
  if hasLoan reference then throw "anchored operations must retain the parent reference loan-free"
  unless lentBy held reference do throw "anchored operations must retain the resident on the parent reference"
  let #[(item,itemAt)] := fs.zipIdx.filter (fun (f,_) => !f.entry)
    | throw "anchored operations require one fresh output"
  unless item.ok && !item.err do throw "anchored operations require one success-only output"
  match item.ty with
  | .word => if hasLoan item then throw "anchored word outputs must be loan-free"
  | .ref .word =>
    unless lentBy item reference do throw "anchored ref<word> outputs must depend only on the parent reference"
  | _ => throw "anchored operations require a loan-free word or a parent-loaned ref<word> output"
  let .result ok bad := sig.result | throw "anchored operations require a Result outcome"
  unless env.isScalar ok do throw "anchored operations require one scalar value payload"
  let err ← refusal env bad
  let actuals := if parentInput == 0 then #[reference,held] else #[held,reference]
  let inputs ← matchInputs callee fs (actuals.map fun f => (f.name,f.ty))
  return some {
    callee, formals := fs, inputs, ownerViews := #[referenceAt],
    copiedWord := some itemAt, ok := {outputs := #[itemAt]}, err}

private def located (path : String) (name : Token) : Except String α → Except String α
  | .error why => failAt path name.toSite "S_LIBRARY" why
  | .ok a => .ok a

/-- Register producers before checking operations, so the latter know
    the exact parent and instantiated carrier of every resident. -/
def prepareResidents (c : Catalog) (sources : Array (String × ParsedModule))
    (env : TypeEnv) (decls : Std.HashMap String Decl) : Except String (TypeEnv × Plans) := do
  let candidates := sources.flatMap fun (path,m) =>
    let names := Resident.candidates m.declarations
    m.declarations.filterMap fun d => if names.contains d.name.text then some (path,d) else none
  if candidates.isEmpty then return (env,{})
  let ordinary := {env with resources := env.resources.filter (fun _ finalizer => finalizer.isSome)}
  let owners ← located sources[0]!.1 sources[0]!.2.name (resourceTypes c ordinary decls)
  let wanted := Std.HashMap.ofList (candidates.toList.map fun (_,d) => (d.name.text,d))
  let mut roles := env.residents
  let mut producers := env.residentProducers
  let mut plans : Plans := {}
  for (path,m) in sources do
    for d in m.declarations do
      let .function fn := d.value | continue
      let some sig := env.signatures[d.name.text]? | continue
      let .result (.named good) bad := sig.result | continue
      let some role := wanted[good]? | continue
      let some (info,plan) ← located path d.name (acquire c env owners role d fn sig bad roles[good]?) | continue
      roles := roles.insert good info
      producers := producers.insert d.name.text good
      plans := plans.insert d.name.text plan
  for (path,role) in candidates do
    unless roles.contains role.name.text do
      if role.isPublic then failAt path role.name.toSite "S_OPERATION" "view and duty declarations must be private"
      failAt path role.name.toSite "S_LIBRARY" "resident role lacks a checked producer"
  let types := {env with residents := roles, residentProducers := producers}
  for (path,m) in sources do
    for d in m.declarations do
      let .function fn := d.value | continue
      unless (fn.body matches .provider ..) && !plans.contains d.name.text do continue
      let some sig := types.signatures[d.name.text]? | continue
      if let some plan ← located path d.name (operation? c types owners d fn sig) then
        plans := plans.insert d.name.text plan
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
