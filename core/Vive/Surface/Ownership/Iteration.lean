-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Surface.Provider.Model

namespace Vive.Surface.Ownership.Iteration

/-- Exact Source identity and its already bound terminal. Physical equality
    never equates two keys or supplies a phase conversion. -/
structure Resource where
  finalizer : String
  physical : String
  deriving Inhabited

/-- The original Source binding transfers once under either transport. A split
    arm can return its original physical input; stored calls return a variant. -/
structure Transfer where
  input : Ty
  result : Ty
  callee : String
  inputFormal : Nat
  owners : Array Ty
  finalizers : Array String
  stored : Bool
  deriving Inhabited

structure Permission where
  resources : Std.HashMap String Resource := {}
  transfers : Std.HashMap String Transfer := {}
  deriving Inhabited

private abbrev Plans := Std.HashMap String Provider.CallPlan

private def privateProvider (d : Decl) : Bool :=
  !d.isPublic && (match d.value with
    | .function fn => (fn.body matches .provider .. | .signature)
    | _ => false)

/-- An invalid member invalidates this whole candidate. Do not silently turn a
    malformed phase graph into a smaller apparently valid resource group. -/
@[noinline] private def resources? (m : ParsedModule) (types : TypeEnv) (plans : Plans) :
    Option (Std.HashMap String Resource) := Id.run do
  let mut result := {}
  for d in m.declarations do
    let .resource close := d.value | continue
    unless !d.isPublic do return none
    let some close := close | return none
    let some terminal := m.declarations.find? (·.name.text == close.text) | return none
    unless privateProvider terminal do return none
    let some sig := types.signatures[close.text]? | return none
    unless sig.params.size == 1 && sig.params[0]?.any (fun p => p.2 == .named d.name.text) &&
        sig.modes == #[.take] do return none
    let .result good bad := sig.result | return none
    unless types.isScalar good && types.isScalar bad do return none
    let some plan := plans[close.text]? | return none
    unless plan.inputs.size == 1 do return none
    let some at_ := plan.inputs[0]? | return none
    let some original := plan.formals[at_]? | return none
    unless original.entry && !original.ok && !original.err &&
        !Provider.hasLoan original && !original.ty.isScalar do return none
    -- Cleanup cannot leave a fresh owner or a boxed result requiring another
    -- terminal. Word outputs retain their existing discard/publication policy.
    if plan.formals.any (fun f => !f.ty.isScalar && (f.ok || f.err)) then return none
    let some physical := types.ownerTypes[d.name.text]? | return none
    unless physical == original.ty.spelling do return none
    result := result.insert d.name.text {finalizer := close.text, physical}
  unless !result.isEmpty do return none
  return some result

@[noinline] private def transfer? (m : ParsedModule) (types : TypeEnv)
    (resources : Std.HashMap String Resource) (d : Decl) (plan : Provider.CallPlan) :
    Option Transfer := Id.run do
  unless privateProvider d do return none
  let some sig := types.signatures[d.name.text]? | return none
  unless !sig.params.isEmpty && sig.params.size == sig.modes.size &&
      sig.params.size == plan.inputs.size && sig.modes[0]? == some .take do return none
  let input := sig.params[0]!.2
  let .named inputName := input | return none
  let some inputResource := resources[inputName]? | return none
  for i in [1:sig.params.size] do
    unless types.isScalar sig.params[i]!.2 && sig.modes[i]? == some .value do return none
    let some formal := plan.formals[plan.inputs[i]!]? | return none
    unless formal.entry && formal.ty == .word && !Provider.hasLoan formal do return none
  let inputFormal := plan.inputs[0]!
  let some original := plan.formals[inputFormal]? | return none
  unless original.entry && original.ty.spelling == inputResource.physical &&
      !Provider.hasLoan original do return none
  let .named resultName := sig.result | return none
  let some declaration := m.declarations.find? (·.name.text == resultName) | return none
  unless !declaration.isPublic && (declaration.value matches .sum ..) do return none
  let some arms := types.sums[resultName]? | return none
  unless !arms.isEmpty do return none
  let mut owners := #[]
  let mut finalizers := #[]
  for (_,fields) in arms do
    unless fields.size ≤ 2 do return none
    let some owner := fields[0]? | return none
    let .named name := owner | return none
    let some resource := resources[name]? | return none
    unless (fields.extract 1 fields.size).all types.isScalar do return none
    owners := owners.push owner
    finalizers := finalizers.push resource.finalizer
  if let some stored := plan.stored then
    unless !original.ok && !original.err && !stored.copyable do return none
    let some output := plan.formals[stored.slot]? | return none
    unless !output.entry && output.ok && !output.err && output.ty == stored.ty do return none
    if plan.formals.any (fun f => !f.ty.isScalar && f.err) then return none
    unless stored.arms.size == arms.size do return none
    for (tag,fields) in arms do
      let some (_,physicalFields) := stored.arms.find? (·.1 == tag) | return none
      unless physicalFields.size == fields.size do return none
      for field in fields, physical in physicalFields do
        if types.isScalar field then
          unless physical == .word do return none
        else
          let some resource := resources[field.spelling]? | return none
          unless physical.spelling == resource.physical do return none
  else
    -- A split physical input may be the selected returned owner. Do not impose
    -- the stored variant's consumed-both mask on this distinct convention.
    unless arms.size == 2 do return none
    for (success,tag) in [(true,"Ok"),(false,"Err")] do
      let some (_,fields) := arms.find? (·.1 == tag) | return none
      let edge := plan.edge success
      let some index := edge.outputs[0]? | return none
      let some output := plan.formals[index]? | return none
      let some resource := resources[fields[0]!.spelling]? | return none
      unless output.ty.spelling == resource.physical &&
          (if success then output.ok else output.err) && !Provider.hasLoan output do return none
      if output.entry && index != inputFormal then return none
      let live := plan.formals.zipIdx.filter fun (f,_) =>
        !f.ty.isScalar && (if success then f.ok else f.err)
      unless live.size == 1 && (live[0]?.any fun (_,at_) => at_ == index) do return none
      if let some _ := edge.singleton then
        unless fields.size == 2 && edge.outputs.size == 1 do return none
      else
        unless edge.outputs.size == fields.size do return none
        if fields.size == 2 then
          let some scalar := plan.formals[edge.outputs[1]!]? | return none
          unless scalar.ty == .word && (if success then scalar.ok else scalar.err) do return none
  return some {
    input, result := sig.result, callee := plan.callee, inputFormal, owners, finalizers
    stored := plan.stored.isSome
  }

/-- This is a projection of actual prepared plans, never a second binder or an
    inference of phase equivalence from physical layouts. -/
@[noinline] def classify (units : Array (String × ParsedModule)) (types : TypeEnv)
    (plans : Plans) : Permission := Id.run do
  let #[(_,unit)] := units | return {}
  unless unit.imports.isEmpty do return {}
  let some resources := resources? unit types plans | return {}
  let mut transfers := {}
  for d in unit.declarations do
    let some plan := plans[d.name.text]? | continue
    if let some fact := transfer? unit types resources d plan then
      transfers := transfers.insert d.name.text fact
  unless !transfers.isEmpty do return {}
  return {resources, transfers}

end Vive.Surface.Ownership.Iteration
