-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Model

namespace Vive.Surface.Provider

/-- Instantiate an explicitly selected provider without losing the original exit and loan facts. -/
def Catalog.select (c : Catalog) (name : String) (types : Array Core.Ty := #[]) :
    Except String (String × Procedure) := do
  if name == "surface_export" then throw s!"{name}: reserved generated entry"
  let p ← c.findProcedure name
  unless p.orderParams.isEmpty && p.floatParam?.isNone do
    throw s!"{name}: constrained Core families require a separate binding"
  unless p.params.length == types.size && types.all (· == .word) do
    throw s!"{name}: supply exactly its explicit Core word type arguments"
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

def matchInputs (target : String) (formals : Array Formal) (args : Array (String × Core.Ty)) :
    Except String (Array Nat) := do
  let mut live : Std.HashMap String (Nat × Core.Ty) := {}
  for (f,i) in formals.zipIdx do
    if f.entry then live := live.insert f.name (i,f.ty)
  let mut mapping := #[]
  for (name,ty) in args do
    let some (i,expected) := live[name]? | do
      if ty.isByteView then
        if let [f] := formals.toList.filter (fun f => f.entry && f.ty == ty) then
          throw s!"{target}: Source view parameter '{name}' must match Core byte formal '{f.name}'"
      throw s!"{target}: unexpected or duplicate parameter '{name}'"
    unless ty == expected do throw s!"{target}: '{name}' requires {expected.spelling}, got {ty.spelling}"
    mapping := mapping.push i
    live := live.erase name
  unless live.isEmpty do throw s!"{target}: missing a live Core formal"
  return mapping

private def retained (f : Formal) := f.entry && f.ok && f.err

private def memoryOrHostInputs (target : String) (formals : Array Formal) : Except String Unit := do
  let mut views := 0
  let mut hosts := 0
  for f in formals do
    if hasLoan f then throw s!"{target}: '{f.name}' carries a loan dependency"
    if f.ty == .word then continue
    if !retained f then throw s!"{target}: borrowed '{f.name}' must be retained on both exits"
    match f.ty with
    | .span | .bytes | .mutbytes => views := views + 1
    | .host (.record _) =>
      unless f.valueInput? == some true do throw s!"{target}: host root '{f.name}' must be val"
      hosts := hosts + 1
    | _ => throw s!"{target}: unsupported input carrier '{f.ty.spelling}'"
  if views > 0 && hosts > 0 then
    throw s!"{target}: a provider cannot mix memory and host views"

private def edge (callee : String) (formals : Array Formal) (success : Bool) (arity : Nat)
    (constant : Option Nat) : Except String EdgePlan := do
  let outputs := formals.zipIdx.filterMap fun (f,i) =>
    if !f.entry && (if success then f.ok else f.err) then some i else none
  if outputs.size == arity then return {outputs}
  if arity == 1 && outputs.isEmpty && constant.isSome then return {singleton := constant}
  throw s!"{callee}: {if success then "success" else "refusal"} needs {arity} output words, found {outputs.size}"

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
  unless n.alternatives.length == arms.size do throw s!"{p.name}: alternative names differ"
  for (tag,types) in arms do
    let some fields := n.alternatives.lookup tag | throw s!"{p.name}: missing Core alternative '{tag}'"
    unless (fields.map (·.subst substitution)).toArray == types do throw s!"{p.name}: incompatible payload for '{tag}'"
  return ⟨i, f.ty, arms, n.uses.contains "copy" && n.uses.contains "forget"⟩

/-- Bind a private Source signature to the public Core declaration selected by the caller. -/
def bindCall (catalog : Catalog) (target : String) (typeArgs : Array Core.Ty)
    (args : Array (String × Core.Ty)) (shape : ResultShape) : Except String CallPlan := do
  let (callee,proc) ← catalog.select target typeArgs
  let formals := proc.formals.toArray
  let inputs ← matchInputs callee formals args
  let mut plan : CallPlan := {callee,formals,inputs}
  match shape with
  | .variant arms =>
    for i in inputs do
      let some f := formals[i]? | throw "invalid Core formal index"
      unless f.ty == .word && retained f && !hasLoan f do throw s!"{callee}: variant input '{f.name}' must be a retained word"
    return {plan with stored := some (← storedVariant catalog proc arms)}
  | .single _ _ | .words _ _ =>
    memoryOrHostInputs callee formals
    for f in formals do
      unless f.entry || f.ok || f.err do throw s!"{callee}: vacant '{f.name}' is unused by both exits"
    let (okN,errN,okOne,errOne) := match shape with
      | .words ok err => (ok,err,none,none)
      | .single ok err => (1,1,ok,err)
      | .variant _ => (0,0,none,none)
    if okN > 3 || errN > 3 then throw s!"{callee}: structured exits support up to three word fields"
    plan := {plan with ok := ← edge callee formals true okN okOne, err := ← edge callee formals false errN errOne}
    return plan

/-- Map Source argument homes onto a complete frame in Core order. Vacant entries
    already have storage selected by the emitter; no owner is created or duplicated. -/
def CallPlan.actuals (p : CallPlan) (arguments vacantHomes : Array String) : Array String := Id.run do
  let mut homes := vacantHomes
  for (actual,i) in arguments.zip p.inputs do homes := homes.set! i actual
  return homes

end Vive.Surface.Provider
