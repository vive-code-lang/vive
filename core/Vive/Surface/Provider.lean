-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Model
import Vive.Surface.Provider.Inputs
import Vive.Analysis.Associations
import Vive.Core.Requirements.Predicate

namespace Vive.Surface.Provider

/-- Instantiate an explicitly selected provider without losing the original exit and loan facts. -/
def Catalog.select (c : Catalog) (name : String) (types : Array Core.Ty := #[]) :
    Except String (String × Procedure) := do
  if name == "surface_export" then throw s!"{name}: reserved generated entry"
  let p ← c.findProcedure name
  unless p.orderParams.isEmpty && p.floatParam?.isNone do
    throw s!"{name}: constrained Core families require a separate binding"
  unless types.all (· == .word) do throw s!"{name}: supply exactly its explicit Core word type arguments"
  unless p.params.length == types.size do
    if p.params.isEmpty then throw s!"{name}: use '= {name}' without type arguments"
    let args := ",".intercalate (List.replicate p.params.length "word")
    throw s!"{name}: use '= {name}[{args}]'"
  let substitution := p.params.zip types.toList
  for bound in p.keyParams do
    let some actual := substitution.lookup bound
      | throw s!"{name}: key bound names an unknown type parameter '{bound}'"
    let _ <- (Core.Requirements.Property.check .key [] actual).mapError
      (fun why => s!"{name}: {why}")
  if types.isEmpty then return (name,p)
  -- Only unconditional properties of actual word parameters are discharged.
  -- Conditional, nominal, method and protocol uses remain verbatim.
  let requirements := p.requirements.filter fun use =>
    !(use.selectedBody.isNone && (match use.goal with
      | .property kind (.var parameter) => (substitution.lookup parameter).any fun actual =>
          actual == .word && (Core.Requirements.Property.check kind [] actual).isOk
      | _ => false))
  let target := name ++ "<" ++ String.intercalate "," (types.toList.map (·.spelling)) ++ ">"
  return (target, {p with params := [], keyParams := [], requirements, formals := p.formals.map fun f => {f with ty := f.ty.subst substitution}})

/-- Both the signature binder and the declaration query use these permissions. -/
def Access.checkView (access : Access) (ty : Core.Ty) : Except String Unit := do
  if ty == .span && !access.spans then throw "word spans require the Source span binding option"
  if ty == .bytes && !access.bytes then throw "byte views require the internal provider option"
  if ty == .mutbytes && !access.mutableBytes then throw "mutable bytes require normal Source provider bindings"
  if ty.isHostBorrow && !access.hosts then throw "host records require the Source host binding option"

private def retained (f : Formal) := f.entry && f.ok && f.err

private def memoryOrHostInputs (target : String) (formals : Array Formal) : Except String Unit := do
  for f in formals do
    if hasLoan f then throw s!"{target}: '{f.name}' carries a loan dependency"
    if f.ty == .word then continue
    if !retained f then throw s!"{target}: borrowed '{f.name}' must be retained on both exits"
    match f.ty with
    | .span | .bytes | .mutbytes => pure ()
    | .host (.record _) =>
      unless f.valueInput? == some true do throw s!"{target}: host root '{f.name}' must be val"
    | _ => throw s!"{target}: unsupported input carrier '{f.ty.spelling}'"

private def edge (callee : String) (formals : Array Formal) (success : Bool) (arity : Nat)
    (constant : Option Nat) : Except String EdgePlan := do
  let outputs := formals.zipIdx.filterMap fun (f,i) =>
    if !f.entry && (if success then f.ok else f.err) then some i else none
  if outputs.size == arity then return {outputs}
  if arity == 1 && outputs.isEmpty && constant.isSome then return {singleton := constant}
  throw s!"{callee}: {if success then "success" else "refusal"} needs {arity} output words, found {outputs.size}"

private def differentArms (proc : String) (ty : Core.Ty) (n : Nominal) (arms : Alternatives) : String :=
  let expected := Std.HashSet.ofList (n.alternatives.map Prod.fst)
  let supplied := Std.HashSet.ofList (arms.toList.map Prod.fst)
  let extra := arms.find? fun (tag,_) => !expected.contains tag
  let missing := n.alternatives.find? fun (tag,_) => !supplied.contains tag
  let unknown := extra.elim "" fun (tag,_) => s!" Core has no '{tag}'."
  let needed := missing.elim "" fun (tag,_) => s!" The Surface sum needs '{tag}'."
  s!"{proc}: alternative names differ for '{ty.spelling}'.{unknown}{needed}"

private def payload (types : Array Core.Ty) : String :=
  "(" ++ ",".intercalate (types.toList.map (·.spelling)) ++ ")"

/-- Validate the declared Core variant by constructor name (its declaration order can
    differ from that in Source) and fully substituted payload types. -/
def storedVariant (c : Catalog) (p : Procedure) (arms : Alternatives) :
    Except String StoredVariant := do
  let outs := p.formals.toArray.zipIdx.filter fun (f,_) => !f.entry
  let #[(f,i)] := outs | throw s!"{p.name}: expected one vacant variant output"
  let .named name args := f.ty | throw s!"{p.name}: expected a concrete stored variant"
  let n ← c.findNominal name
  unless f.ok && !f.err && !(hasLoan f) && !n.alternatives.isEmpty && n.params.length == args.length do
    throw s!"{p.name}: variant requires one concrete success-only output"
  let substitution := n.params.zip args
  unless n.alternatives.length == arms.size do throw (differentArms p.name f.ty n arms)
  let alternatives := Analysis.Associations.ofList n.alternatives
  for (tag,types) in arms do
    let some fields := alternatives.lookup tag | throw (differentArms p.name f.ty n arms)
    let expected := (fields.map (·.subst substitution)).toArray
    unless expected == types do
      throw s!"{p.name}: incompatible payload for '{tag}'. Core '{f.ty.spelling}' uses {payload expected}. Surface binds {payload types}."
  return ⟨i, f.ty, arms, n.uses.contains "copy" && n.uses.contains "forget"⟩

/-- Bind a private Source signature to the public Core declaration selected by the caller. -/
def bindSelected (catalog : Catalog) (callee : String) (proc : Procedure)
    (args : Array (String × Core.Ty)) (shape : ResultShape) : Except String CallPlan := do
  let formals := proc.formals.toArray
  let inputs ← (Inputs.of formals).bind callee args
  let plan : CallPlan := {callee,formals,inputs}
  let words := fun okN errN okOne errOne => do
    memoryOrHostInputs callee formals
    for f in formals do
      unless f.entry || f.ok || f.err do throw s!"{callee}: vacant '{f.name}' is unused by both exits"
    pure {plan with ok := ← edge callee formals true okN okOne, err := ← edge callee formals false errN errOne}
  match shape with
  | .variant arms =>
    memoryOrHostInputs callee (formals.filter (·.entry))
    unless formals.all (fun f => !f.entry || retained f) do throw s!"{callee}: variant inputs must be retained"
    return {plan with stored := some (← storedVariant catalog proc arms)}
  | .single ok err => words 1 1 ok err
  | .words ok err => words ok err none none

def bindCall (catalog : Catalog) (target : String) (typeArgs : Array Core.Ty)
    (args : Array (String × Core.Ty)) (shape : ResultShape) : Except String CallPlan := do
  let (callee,proc) ← catalog.select target typeArgs
  bindSelected catalog callee proc args shape

end Vive.Surface.Provider
