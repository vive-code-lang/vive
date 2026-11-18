-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model

namespace Vive.Surface.Ownership.Signatures

private def productChild (env : TypeEnv) (ty : Ty) : Option Ty := do
  let (_,child) ← (env.fields ty)[0]?
  guard (env.isResource child)
  return child

private def carrier (env : TypeEnv) : Ty → Bool
  | .result product _ => (productChild env product).isSome
  | _ => false

private def scalarReturn (env : TypeEnv) : Ty → Bool
  | .result a b => env.isScalar a && env.isScalar b
  | t => env.isScalar t

/-- Only the explicit mode may introduce this private input hole. Resource
    identity is determined separately from prepared checked constraints. -/
def privateViewInference (env : TypeEnv) (d : Decl) (fn : FunctionDecl) : Bool :=
  !d.isPublic && fn.typeParameters.isEmpty && (fn.body matches .statements _) &&
    fn.effects.isNone &&
    (fn.params.filter (fun p => p.mode == .view && p.type.isNone)).size == 1 &&
    fn.params.all (fun p => p.mode == .value || (p.mode == .view && p.type.isNone)) &&
    (match fn.result.map env.resolve with
      | some (.result good bad) => env.isScalar good && env.isScalar bad
      | some ty =>
        let scalar := fun t => env.isScalar t && !env.isResource t && !env.isRecord t &&
          !env.isOutcome t && !env.ownerTypes.contains t.spelling
        scalar ty || (match ty with
          | .named n => !env.isScalar ty && !env.ownerTypes.contains n &&
              (env.sums[n]?).any (fun variants => !variants.isEmpty &&
                variants.all (fun (_,fields) => fields.all scalar))
          | _ => false)
      | none => false)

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

def privateViewContract (env : TypeEnv) (d : Decl) (fn : FunctionDecl)
    (params : Array (Prod String Ty)) : Bool :=
  privateViewInference env d fn && params.size == fn.params.size &&
    (fn.params.zip params).all (fun (p,(_,ty)) =>
      if p.mode == .view && p.type.isNone then inferredViewResource env ty
      else p.mode == .value && env.isScalar ty)

/-- Anchored view/duty pairs have a separate convention; an ordinary handle
    with a synchronous finalizer admits one incoming owner per call. -/
def ordinaryInputs (env : TypeEnv) (path : String) (name : Token) (params : Array (String × Ty)) :
    Except String Unit := do
  if (params.filter (fun (_,t) => (env.resources[t.spelling]?).any Option.isSome ||
      namedOwnerShape env t)).size > 1 then
    failAt path name.toSite "S_RESOURCE" "a Surface call supports at most one ordinary owner"

/-- The retained-pair value contract adds no owning result or scalar extras. -/
private def retainedPairContract (env : TypeEnv) (sig : FunctionType) : Bool :=
  sig.params.size == 2 && sig.modes == #[.edit,.edit] &&
    sig.params.all (fun (_,ty) => env.isResource ty &&
      (env.resources[ty.spelling]?).any Option.isSome) &&
    (match sig.result with
      | .result good bad => env.isScalar good && env.isScalar bad &&
          (env.domain good).any (fun r => r.lower == r.upper) &&
          (env.domain bad).any (fun r => r.lower == r.upper)
      | _ => false)

/-- Source eligibility only; the provider binder must separately validate the
    actual checked two-buffer frame. -/
def retainedPairHeader (env : TypeEnv) (d : Decl) (fn : FunctionDecl) (sig : FunctionType) : Bool :=
  !d.isPublic && (fn.body matches .provider ..) && !fn.effects.any (fun effects => !effects.isEmpty) &&
    retainedPairContract env sig

/-- A fact derived from one typed return-call, not caller-supplied authority. -/
structure RetainedPairForward where
  target : String
  site : Prod Nat Nat
  origins : Array (Prod Nat Nat)
  deriving Inhabited

structure RetainedPairCalls where
  names : Std.HashSet String := {}
  forwards : Std.HashMap String RetainedPairForward := {}
  deriving Inhabited

private def retainedPairForward? (env : TypeEnv) (f : CheckedFunction) : Option RetainedPairForward := do
  let .function fn := f.decl.value | none
  let .statements #[.ret _ (some (.call target args))] := fn.body | none
  let sig <- env.signatures[f.decl.name.text]?
  let supplied <- env.signatures[target.text]?
  guard (retainedPairContract env sig && retainedPairContract env supplied)
  guard (f.effects.isEmpty && !fn.effects.any (fun effects => !effects.isEmpty))
  guard (fn.typeParameters.isEmpty && fn.params.size == 2 && f.params.size == 2 && args.size == 2)
  guard (fn.params.all (fun p => p.mode == .edit && p.type.isSome))
  guard (f.result == supplied.result && sig.result == supplied.result)
  let call <- f.exprs[target.toSite.key]?
  guard (call.call == some (.procedure target.text) && call.type == f.result)
  let mut origins := #[]
  for ((_,ty),arg) in supplied.params.zip args do
    let .name actual := arg | none
    let origin <- f.origins[actual.toSite.key]?
    let some j := (List.range fn.params.size).find? (fun j =>
      fn.params[j]!.name.toSite.key == origin.toSite.key) | none
    guard (f.params[j]!.2 == ty && (f.exprs[actual.toSite.key]?).any (fun info => info.type == ty))
    guard (!origins.contains origin.toSite.key)
    origins := origins.push origin.toSite.key
  return {target := target.text, site := target.toSite.key, origins}

/-- Provider preparation must precede this derivation: seeds are real typed
    private bindings already checked against their Core catalog. A reverse work
    list admits only strict forwarding paths ending at those seeds; cycles with
    no seed remain denied. Generated export aliases retain immediate call sites. -/
def retainedPairCalls (env : TypeEnv) (typed : Array CheckedFunction) : RetainedPairCalls := Id.run do
  let mut result : RetainedPairCalls := {}
  let mut pending : Std.HashMap String (Array (Prod String RetainedPairForward)) := {}
  let mut queue : Array String := #[]
  for f in typed do
    if let .function fn := f.decl.value then
      if let some sig := env.signatures[f.decl.name.text]? then
        if retainedPairHeader env f.decl fn sig && f.effects.isEmpty then
          result := {result with names := result.names.insert f.decl.name.text}
          queue := queue.push f.decl.name.text
    if let some fact := retainedPairForward? env f then
      pending := pending.insert fact.target ((pending.getD fact.target #[]).push (f.decl.name.text,fact))
  let mut cursor := 0
  while cursor < queue.size do
    let target := queue[cursor]!
    cursor := cursor + 1
    for (name,fact) in pending.getD target #[] do
      unless result.names.contains name do
        result := {names := result.names.insert name, forwards := result.forwards.insert name fact}
        queue := queue.push name
  return result

/-- Recognize only a final direct call after ordinary bindings/assignments.
    This is syntax eligibility, not a transfer or provider-authority proof. -/
def directCallReturn? (f : FunctionDecl) : Option (Token × Array Expr) := do
  let some (.named _) := f.result | none
  let .statements body := f.body | none
  let some (.ret _ (some (.call target args))) := body.back? | none
  unless body.toList.dropLast.all (fun
      | .bind .. | .assign .. => true
      | _ => false) do none
  return (target,args)

/-- Recognize the original named formal after a bind/assign prefix. This is
    syntax eligibility, not a type, mapping, visibility or availability proof. -/
def directInputReturn? (f : FunctionDecl) (formal : String) : Option Token := do
  let some (.named _) := f.result | none
  let .statements body := f.body | none
  let some (.ret _ (some (.name actual))) := body.back? | none
  unless actual.text == formal && body.toList.dropLast.all (fun
      | .bind .. | .assign .. => true
      | _ => false) do none
  return actual

/-- Direct-call syntax may defer a return only when it names the original
    taking formal. Exact type, target authority and origin are resolved later. -/
def directInputCallReturn? (f : FunctionDecl) (formal : String) : Option (Token × Array Expr) := do
  let (target,args) ← directCallReturn? f
  guard (args.any fun arg => match arg with
    | .name actual => actual.text == formal
    | _ => false)
  return (target,args)

private def directStoredReturn (m : CheckedModule) (publicNames : Std.HashSet String)
    (f : CheckedFunction) (decl : FunctionDecl) : Except String Unit := do
  let env := m.types
  let unsupported := fun (s : Site) => failAt f.path s "S_UNSUPPORTED"
    "owning returns require a direct public provider call with one take owner and scalar extras"
  let some (target,args) := directCallReturn? decl | unsupported f.decl.name.toSite
  let some callee := m.functions.find? (fun g => g.decl.name.text == target.text)
    | unsupported target.toSite
  let .function supplied := callee.decl.value | unsupported target.toSite
  unless publicNames.contains target.text && (supplied.body matches .provider ..) do
    unsupported target.toSite
  unless (f.exprs[target.toSite.key]?).any (fun info =>
      info.call == some (.procedure target.text)) do unsupported target.toSite
  unless f.result == callee.result do
    failAt f.path target.toSite "S_TYPE" "returned provider must preserve the exact named outcome"
  -- A generated carrier is not a stored provider mapping. Do not infer nominal
  -- identity or authority by comparing Core spellings or physical layouts.
  unless env.isOutcome f.result && env.ownerTypes.contains f.result.spelling do
    unsupported f.decl.name.toSite
  let owners := (List.range f.params.size).filter (fun i => env.isResource f.params[i]!.2)
  let [owner] := owners | failAt f.path f.decl.name.toSite "S_RESOURCE" "a direct owning return requires exactly one ordinary owner input"
  unless (env.resources[f.params[owner]!.2.spelling]?).any Option.isSome do
    unsupported decl.params[owner]!.name.toSite
  unless decl.params[owner]!.mode == .take do
    failAt f.path decl.params[owner]!.name.toSite "S_RESOURCE" "owning input requires explicit take"
  for p in decl.params, (_,ty) in f.params do
    if p.name.text != f.params[owner]!.1 then
      unless p.mode == .value && env.isScalar ty do unsupported p.name.toSite
  let some sig := env.signatures[target.text]? | unsupported target.toSite
  let takes := (List.range sig.params.size).filter (fun i =>
    env.isResource sig.params[i]!.2 && sig.modes[i]? == some .take)
  let [taken] := takes | unsupported target.toSite
  let some (.name actual) := args[taken]? | unsupported target.toSite
  unless (f.origins[actual.toSite.key]?).any (fun origin =>
      origin.toSite.key == decl.params[owner]!.name.toSite.key) do
    unsupported actual.toSite
  let model := Model.infer env
  let copyable := fun ty => env.isScalar ty ||
    ((env.isRecord ty || env.isOutcome ty) && !model.linear ty)
  let .statements body := decl.body | unsupported f.decl.name.toSite
  for st in body.toList.dropLast do
    match st with
    | .bind _ _ value | .assign _ value =>
      unless (f.exprs[value.site.key]?).any (fun info => copyable info.type) do
        unsupported st.site
    | _ => unsupported st.site
  -- Existing elaboration checks all actual/result types; the existing ownership
  -- walk checks availability, prior takes, caller transfer and failure cleanup.

private def checkFunction (env : TypeEnv) (path : String) (d : Decl) (f : FunctionDecl)
    (isPublic : Bool) : Except String Unit := do
  let some result := f.result.map env.resolve | return
  let namedInputs := f.params.filter (fun p => p.type.any (fun t => namedOwnerShape env (env.resolve t)))
  unless namedInputs.isEmpty do
    unless f.body matches .statements _ do
      failAt path d.name.toSite "S_UNSUPPORTED" "stored owning inputs require a Source body"
    unless namedInputs.size == 1 do
      failAt path d.name.toSite "S_RESOURCE" "a consuming helper admits exactly one stored owner input"
    let input := namedInputs[0]!
    unless input.mode == .take do
      failAt path input.name.toSite "S_RESOURCE" "owning input requires explicit take"
    for p in f.params do
      unless p.name.text == input.name.text do
        unless p.mode == .value && p.type.any (fun t => env.isScalar (env.resolve t)) do
          failAt path p.name.toSite "S_UNSUPPORTED" "stored owning helpers require explicit scalar value extras"
    unless scalarReturn env result do
      let directInputCall := input.type.any (fun ty => env.resolve ty == result) &&
        (directInputCallReturn? f input.name.text).isSome
      if isPublic && (directInputReturn? f input.name.text).isNone && !directInputCall then
        failAt path d.name.toSite "S_VISIBILITY" "public stored envelope returns require the original input or checked direct call"
      unless (directInputReturn? f input.name.text).isSome || (directCallReturn? f).isSome do
        failAt path d.name.toSite "S_UNSUPPORTED" "stored envelope returns require a named input or checked Source call"
    return
  if (directCallReturn? f).isSome &&
      (env.alternatives result).any (fun (_,fields) => fields.any env.isResource) then
    ordinaryInputs env path d.name (f.params.filterMap fun p =>
      p.type.map fun ty => (p.name.text,env.resolve ty))
  let goodResult := (productChild env result).isSome
  let carrierResult := carrier env result
  let annotated := f.params.map fun p => p.type.map env.resolve
  let carrierInputs := annotated.filterMap id |>.filter (carrier env)
  let isProductInput := fun t => (productChild env t).isSome || (goodResult && env.isResource t)
  let productInputs := annotated.filterMap id |>.filter isProductInput
  unless goodResult || carrierResult || !carrierInputs.isEmpty || !productInputs.isEmpty do return
  if isPublic then failAt path d.name.toSite "S_VISIBILITY" "owning product signatures require private visibility"
  unless f.body matches .statements .. do failAt path d.name.toSite "S_UNSUPPORTED" "owning product signatures require a Source body"
  if let .result _ err := result then
    if carrierResult && !env.isScalar err then failAt path d.name.toSite "S_TYPE" "owning Result error requires a scalar contract"
  if carrierResult && carrierInputs.isEmpty then
    for p in f.params, ty? in annotated do
      let some ty := ty? | failAt path p.name.toSite "S_SIGNATURE" "owning Result factory inputs require explicit scalar contracts"
      unless p.mode == .value && env.isScalar ty do failAt path p.name.toSite "S_UNSUPPORTED" "owning Result factories admit only scalar value inputs"
    return
  let useCarrier := !carrierInputs.isEmpty
  let candidates := if useCarrier then carrierInputs else productInputs
  let #[input] := candidates | do
    if candidates.isEmpty then failAt path d.name.toSite "S_UNSUPPORTED" "owned results require a direct wrapper or child take helper"
    failAt path d.name.toSite "S_RESOURCE" "a consuming product helper admits exactly one owner input"
  for p in f.params, ty? in annotated do
    if ty? == some input then
      unless p.mode == .take do failAt path p.name.toSite "S_RESOURCE" "owning input requires explicit take"
      if let .result _ err := input then
        unless env.isScalar err do failAt path p.name.toSite "S_TYPE" "owning Result error requires a scalar contract"
    else if p.mode != .value || ty?.any (!env.isScalar ·) then
      failAt path p.name.toSite "S_UNSUPPORTED" "consuming product helpers require scalar extra inputs"
  if useCarrier && carrierResult then
    unless input == result do failAt path d.name.toSite "S_TYPE" "carrier forwarder requires the exact input Result contract"
  else if !useCarrier && goodResult then
    unless (productChild env input).getD input == (productChild env result).get! do
      failAt path d.name.toSite "S_TYPE" "owned result must retain the exact child nominal"
  else unless scalarReturn env result do
    failAt path d.name.toSite "S_UNSUPPORTED" "consuming product helpers require scalar or scalar Result output"

/-- Validate modes and declared helper boundaries before the provider can mistake a
    product prototype for a physical call, or type inference visits its body. -/
def admit (env : TypeEnv) (units : Array (String × ParsedModule)) (publicNames : Std.HashSet String := {}) : Except String Unit := do
  if env.resources.isEmpty then return
  for (path,m) in units do
    for d in m.declarations do
      match d.value with
      | .function f => checkFunction env path d f (d.isPublic || publicNames.contains d.name.text)
      | .sum arms =>
        if arms.any (fun (_,fields) => fields.any (fun t => (productChild env (env.resolve t)).isSome)) then
          failAt path d.name.toSite "S_UNSUPPORTED" "owning product sums require a separate profile"
      | _ => pure ()

/-- A private helper may infer scalar extras, but inferring a record or owner must
    not implicitly select an owning convention or widen a consuming signature. -/
def resolved (m : CheckedModule) (publicNames : Std.HashSet String := {}) : Except String Unit := do
  let env := m.types
  let publicOwning := fun t => publicNames.contains t.spelling &&
    (env.alternatives t).any (fun (_,fields) => fields.any env.isResource)
  if env.resources.isEmpty then return
  let pairCalls := retainedPairCalls env m.functions
  for f in m.functions do
    let .function decl := f.decl.value | continue
    for p in f.params do
      if publicOwning p.2 || namedOwnerShape env p.2 then
        unless storedNamedOwner env p.2 && (decl.body matches .statements _) do
          failAt f.path f.decl.name.toSite "S_UNSUPPORTED" "owning outcome inputs require an exact stored Source contract"
    let publicFormal := match f.params.filter (fun (_,t) => namedOwnerShape env t) with
      | #[(name,input)] => publicOwning f.result && input == f.result &&
          (directInputReturn? decl name).isSome && decl.params.any (fun p =>
            p.name.text == name && p.mode == .take && (p.type.any (fun ty => ty matches .named _)))
      | _ => false
    let publicCall := match f.params.filter (fun (_,t) => namedOwnerShape env t) with
      | #[(name,input)] => publicOwning f.result && input == f.result &&
          (directInputCallReturn? decl name).isSome && decl.params.any (fun p =>
            p.name.text == name && p.mode == .take && (p.type.any (fun ty => ty matches .named _)))
      | _ => false
    if (decl.body matches .statements _) && publicOwning f.result && !publicFormal && !publicCall then
      directStoredReturn m publicNames f decl
    if namedOwnerShape env f.result && f.params.any (fun (_,t) => namedOwnerShape env t) then
      let unsupported := fun (s : Site) => failAt f.path s "S_UNSUPPORTED"
        "stored envelope returns require a named input or checked Source call and scalar work"
      unless publicFormal || publicCall || (!f.decl.isPublic && !publicNames.contains f.decl.name.text &&
          !publicNames.contains f.result.spelling) do
        failAt f.path f.decl.name.toSite "S_VISIBILITY" "stored envelope returns require a private nominal or exact public input"
      let #[(name,input)] := f.params.filter (fun (_,t) => namedOwnerShape env t)
        | failAt f.path f.decl.name.toSite "S_RESOURCE" "stored envelope returns require one owner input"
      unless input == f.result do
        failAt f.path f.decl.name.toSite "S_TYPE" "returned envelope must preserve the exact input nominal"
      unless storedNamedOwner env f.result do unsupported f.decl.name.toSite
      let mut returned := directInputReturn? decl name
      if returned.isNone then
        let some (target,args) := directCallReturn? decl | unsupported f.decl.name.toSite
        let some callee := m.functions.find? (fun g => g.decl.name.text == target.text)
          | unsupported target.toSite
        let .function supplied := callee.decl.value | unsupported target.toSite
        -- A public-nominal caller may compose an ordinarily resolved public
        -- Source target, or a private target in its own checked unit. Retain
        -- S-MODULE-019's private-only target gate for private nominals.
        -- Resolve records original public declaration visibility in publicNames
        -- before hiding imported function declarations in the lowered unit.
        -- Path equality alone grants no authority: resolved procedure evidence,
        -- canonical declaration visibility and exact signatures are required.
        let sameUnitPrivate := callee.path == f.path && !callee.decl.isPublic &&
          !publicNames.contains target.text
        let targetAllowed := if publicCall then
            publicNames.contains target.text || sameUnitPrivate
          else sameUnitPrivate
        unless targetAllowed && (supplied.body matches .statements _) do
          unsupported target.toSite
        unless (f.exprs[target.toSite.key]?).any (fun info =>
            info.call == some (.procedure target.text)) do unsupported target.toSite
        let some sig := env.signatures[target.text]? | unsupported target.toSite
        unless sig.params == callee.params && sig.result == callee.result &&
            sig.modes == supplied.params.map (·.mode) && args.size == callee.params.size do
          unsupported target.toSite
        unless callee.result == f.result do
          failAt f.path target.toSite "S_TYPE" "returned call must preserve the exact envelope nominal"
        let takes := (List.range sig.params.size).filter (fun i => namedOwnerShape env sig.params[i]!.2)
        let [taken] := takes | unsupported target.toSite
        unless sig.params[taken]!.2 == input && sig.modes[taken]? == some .take do
          unsupported target.toSite
        for ((_,ty),i) in sig.params.zipIdx do
          if i != taken then
            unless env.isScalar ty && sig.modes[i]? == some .value do unsupported target.toSite
        let some (.name actual) := args[taken]? | unsupported target.toSite
        unless actual.text == name do unsupported actual.toSite
        returned := some actual
      let some actual := returned | unsupported f.decl.name.toSite
      let some formal := decl.params.find? (fun p => p.name.text == name) | unsupported actual.toSite
      unless (f.origins[actual.toSite.key]?).any (fun origin =>
          origin.toSite.key == formal.name.toSite.key) do unsupported actual.toSite
      let .statements body := decl.body | unsupported f.decl.name.toSite
      for st in body.toList.dropLast do
        match st with
        | .bind _ _ value | .assign _ value =>
          unless (f.exprs[value.site.key]?).any (fun info => env.isScalar info.type) do
            unsupported st.site
        | _ => unsupported st.site
    let inferredView := !publicNames.contains f.decl.name.text && f.effects.isEmpty &&
      privateViewContract env f.decl decl f.params
    let productBoundary := (productChild env f.result).isSome || f.params.any fun (_,t) =>
      (productChild env t).isSome || carrier env t || namedOwnerShape env t
    for p in decl.params, (_,t) in f.params do
      if p.type.isNone then
        if env.isResource t && !inferredView then
          failAt f.path p.name.toSite "S_RESOURCE" "owner inputs require an explicit resource type and access mode"
        if (productChild env t).isSome || carrier env t || namedOwnerShape env t then
          failAt f.path p.name.toSite "S_INFERENCE" "a consuming product input requires an explicit contract"
        if productBoundary && !env.isScalar t then
          failAt f.path p.name.toSite "S_UNSUPPORTED" "consuming product helpers require scalar extra inputs"
    if (decl.body matches .statements ..) && !pairCalls.forwards.contains f.decl.name.text then
      ordinaryInputs env f.path f.decl.name f.params

end Vive.Surface.Ownership.Signatures
