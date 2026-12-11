-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Shape

namespace Vive.Surface.Ownership.Signatures

/-- Only private, authored views participate in resource inference. -/
def privateViewInference (d : Decl) (fn : FunctionDecl) : Bool :=
  !d.isPublic && fn.typeParameters.isEmpty && (fn.body matches .statements _) &&
    fn.params.any (fun p => p.mode == .view && p.type.isNone)

/-- A value inferred at a private input or result cannot introduce custody.
    The type must name a scalar or a closed copyable product or sum. -/
@[inline] def inferredValue (env : TypeEnv) (ty : Ty) : Bool :=
  (coreType? env ty).isNone && !env.hasResident ty &&
    (env.isRecord ty || env.isOutcome ty || env.isScalar ty)

/-- The prepared Source nominal and its exact finalizer establish this ordinary
    retained input. Carrier spellings never equate different Source resources. -/
def inferredViewResource (env : TypeEnv) (ty : Ty) : Bool := Id.run do
  unless env.isResource ty && env.ownerTypes.contains ty.spelling &&
      !env.pendingRoots.contains ty.spelling do return false
  let some (some finalizer) := env.resources[ty.spelling]? | return false
  let some sig := env.signatures[finalizer]? | return false
  return sig.params.size == 1 && (sig.params[0]?).any (fun p => p.2 == ty) &&
    sig.modes == #[.take] && (match sig.result with
      | .result good bad => env.isScalar good && env.isScalar bad
      | _ => false)

/-- A direct relay of an owning result needs its own return contract.
    Check the declared producer before a caller tries to match its result.
    A bare outcome tag can instead construct a copyable alternative. -/
private def owningRelay (env : TypeEnv) (body : FunctionBody) : Bool := Id.run do
  let .statements #[.ret _ (some (.call target _))] := body | return false
  unless env.signatures[target.text]?.any (fun f => env.isLinear f.result) do return false
  let tag := target.tagName
  for (_, arms) in env.sums do
    if arms.any (·.1 == tag) then return false
  return tag != "Ok" && tag != "Err"

/-- Check visibility before a private owning product can be treated as an
    external ABI. Source calls establish transfers from the resolved modes. -/
def admit (env : TypeEnv) (units : Array (String × ParsedModule)) (publicNames : Std.HashSet String := {}) : Except String Unit := do
  let privateResources := Std.HashSet.ofList <| units.toList.flatMap fun (_,m) =>
    m.declarations.toList.filterMap fun d =>
      if !d.isPublic && (d.value matches .resource _) then some d.name.text else none
  for (path,m) in units do
    for d in m.declarations do
      match d.value with
      | .function f =>
        if f.result.isNone && !env.signatures.contains d.name.text && owningRelay env f.body then
          let site := (f.bodySpan.map (·.1) |>.getD d.name).toSite
          failAt path site "S_UNSUPPORTED" "an explicit return contract is required"
        let types := (f.params.filterMap (·.type) ++ f.result.toArray).map env.resolve
        let isPublic := d.isPublic || publicNames.contains d.name.text
        if !(f.body matches .statements _) && types.any (fun t => env.hasRecord t && env.ownerCount t > 0) then
          failAt path d.name.toSite "S_UNSUPPORTED" "generated owning product signatures require a Source body"
        if isPublic then
          for ty in types do
            let fields := (env.alternatives ty).flatMap (·.2)
            if (fields.push ty).any (fun t => privateResources.contains t.spelling) then
              failAt path d.name.toSite "S_VISIBILITY" "public signature exposes a private resource"
      | _ => pure ()

/-- Resolve the same input origins in a body and in a published signature. -/
def residentInputs (env : TypeEnv) (path : String) (params : Array ParamDecl)
    (types : Array (String × Ty)) : Except String (Array ResidentInput) := do
  let mut inputs := #[]
  for (p,i) in params.zipIdx, (_,t) in types do
    unless env.hasResident t do
      if let some origin := p.origin then
        failAt path origin.toSite "S_RESOURCE" "only an anchored resident input can name its parent"
      continue
    let some role := env.residents[t.spelling]?
      | failAt path p.name.toSite "S_RESOURCE" "a resident input must be a named iterator"
    unless role.kind == .anchored && (p.mode == .edit || p.mode == .view) do
      failAt path p.name.toSite "S_RESOURCE" "only an anchored resident can be lent to a helper"
    let parents := types.zipIdx.filter fun ((name,ty),j) =>
      ty == role.parent && params[j]!.mode == .view && p.origin.all (·.text == name)
    let #[(_,parent)] := parents
      | failAt path p.name.toSite "S_RESOURCE" "an iterator needs its parent view, named with @parent when ambiguous"
    inputs := inputs.push {parentInput := parent, residentInput := i}
  return inputs

/-- Package headers have no body in this source set. Resolve their contracts
    once local provider bindings and imported resident roles are both known. -/
def imported (env : TypeEnv) (headers : Array (String × String × Array ParamDecl)) :
    Except String TypeEnv := do
  let mut inputs := env.residentInputs
  for (path,symbol,params) in headers do
    let loans ← residentInputs env path params env.signatures[symbol]!.params
    unless loans.isEmpty do inputs := inputs.insert symbol loans
  return {env with residentInputs := inputs}

/-- Value inference cannot introduce a move or borrow. Destructive inputs
    always transfer the complete nominal place, whichever arm is active. -/
def resolved (m : CheckedModule) : Except String CheckedModule := do
  let mut inputs := m.types.residentInputs
  for f in m.functions do
    let .function decl := f.decl.value | continue
    if m.types.hasResident f.result && !m.types.residentProducers.contains f.decl.name.text then
      failAt f.path f.decl.name.toSite "S_RESOURCE" "only a checked producer can return a resident"
    for p in decl.params, (_,t) in f.params do
      unless m.types.isLinear t do continue
      if p.type.isNone && p.mode != .view then
        failAt f.path p.name.toSite "S_RESOURCE" "owner inputs require an explicit type and access mode"
      if !m.types.isResource t && p.mode != .take then
        failAt f.path p.name.toSite "S_RESOURCE" "owning input requires explicit take"
    let residents ← residentInputs m.types f.path decl.params f.params
    unless residents.isEmpty do inputs := inputs.insert f.decl.name.text residents
  return {m with types := {m.types with residentInputs := inputs}}

end Vive.Surface.Ownership.Signatures
