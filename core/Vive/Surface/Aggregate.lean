-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Layout
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Lowering.Aggregate

open Layout

private def env : Emit TypeEnv := do return (← read).types

private def typeOf (e : Expr) : Emit Ty := do
  let some ty ← typeOf? e | problem e.site "S_TYPE" "missing aggregate type"
  return ty

private def words (ty : Ty) (xs : Array String) : Emit Value := do
  return .ofOperands xs (kindOf (← env) ty)

private def snapshot (s : Site) (xs : Array String) : Emit (Array String) := do
  xs.mapM fun x => do
    let dst ← slot
    moveTo s dst x
    return dst

private def bindWords (name : Token) (ty : Ty) (lanes : Array String) : Emit Unit := do
  if name.text == "_" then return
  let v ← words ty (← snapshot name.toSite lanes)
  bind name {name := v.operand, tail := v.tail, kind := v.kind, type := some ty}

private def bindFields (names : Array Token) (fields : Array Field) (lanes : Array String) : Emit Unit := do
  for (name,f) in names.zip fields do bindWords name f.type (f.select lanes)

/-- Only the selected payload has its nominal type. Unused lanes must be zero at
    the public ABI regardless of whether zero is in any alternative's domain. -/
partial def guardValue (guardScalar : Site → Ty → String → Emit Unit) (s : Site) (ty : Ty) (xs : Array String) : Emit Unit := do
  let types ← env
  if types.isRecord ty then
    for f in recordFields types ty do guardValue guardScalar s f.type (f.select xs)
  else if types.isOutcome ty then
    let variants := arms types ty
    emit s ["le",xs[0]!,toString (variants.size-1),"else",← refusal]
    if xs.size == 1 then return
    let done_ ← fresh
    for arm in variants do
      let last := arm.ordinal+1 == variants.size
      let next ← if last then pure none else do
        let take ← fresh; let next ← fresh
        emit s ["eq",xs[0]!,toString arm.ordinal,"->",take,next]; mark s take
        pure (some next)
      for f in arm.fields do guardValue guardScalar s f.type (f.select xs)
      for unused in xs.extract (arm.width+1) xs.size do emit s ["eq",unused,"0","else",← refusal]
      if let some next := next then jump s done_; mark s next
    mark s done_
  else guardScalar s ty xs[0]!

/-- A copyable constructor is a tuple of word operands. Evaluating an expression
    cannot replace an enclosing scalar binding. The eventual assignment snapshots
    overlapping places once, after all potentially failing arguments have run. -/
private def arguments (eval : Expr → Emit Value) (args : Array Expr) : Emit (Array String) := do
  let mut out := #[]
  for a in args do out := out ++ (← eval a).operands
  return out

/-- Simultaneous word assignment. Only writes that would destroy a later source
    need a saved value; most aggregate destinations are fresh and disjoint. -/
def assignWords (s : Site) (dest src : Array String) : Emit Unit := do
  if let #[d] := dest then return ← moveTo s d src[0]!
  let mut later : Std.HashSet String := {}
  let mut overlap := false
  for (d,v) in (dest.zip src).reverse do
    if d != v && later.contains d then overlap := true
    later := later.insert v
  let values ← if overlap then snapshot s src else pure src
  for d in dest, v in values do moveTo s d v

private def tagged (ty : Ty) (ordinal : Nat) (payload : Array String) : Emit Value := do
  let width := (← env).width ty
  return ← words ty (#[toString ordinal] ++ payload ++ Array.replicate (width-1-payload.size) "0")

def recordValue (eval : Expr → Emit Value) (ty : Ty) (args : Array Expr) : Emit Value := do
  words ty (← arguments eval args)

def alternativeValue (eval : Expr → Emit Value) (ty : Ty) (n : Nat) (args : Array Expr) : Emit Value := do
  tagged ty n (← arguments eval args)

def fieldValue? (eval : Expr → Emit Value) (base : Expr) (name : Token) : Emit (Option Value) := do
  let types ← env
  let some ty ← typeOf? base | return none
  if !types.isRecord ty then return none
  let some f := (recordFields types ty).find? (·.name == name.text)
    | problem name.toSite "S_TYPE" s!"unknown record field {name.text}"
  return some (← words f.type (f.select (← eval base).operands))

def propagate? (eval : Expr → Emit Value) (returnValues : Site → Value → Emit Unit) (tok : Token) (arg : Expr) : Emit (Option Value) := do
  let types ← env
  let .result ok err ← typeOf arg | return none
  let some fn := (← read).fn | return none
  let src := (← eval arg).operands
  let yes ← fresh; let no ← fresh
  emit tok.toSite ["eq",src[0]!,"0","->",yes,no]
  mark tok.toSite no
  let payload := src.extract 1 (1 + types.width err)
  returnValues tok.toSite (← tagged fn.result 1 payload)
  mark tok.toSite yes
  return some (← words ok (src.extract 1 (1 + types.width ok)))

private def dispatch (s : Site) (tag : String) (labels : Array String) : Emit Unit := do
  for i in [:labels.size-1] do
    let next ← if i+2 == labels.size then pure labels.back! else fresh
    emit s ["eq",tag,toString i,"->",labels[i]!,next]
    if i+2 < labels.size then mark s next
  if labels.size == 1 then jump s labels[0]!

/-- Compare logical cleanup state without relying on hash-map iteration order. -/
private def sameOwners (a b : Build) : Bool :=
  a.ownerFailure == b.ownerFailure && a.ownerScopes == b.ownerScopes &&
    a.ownerParent.size == b.ownerParent.size &&
    a.ownerParent.toList.all (fun (k,v) => b.ownerParent[k]? == some v)

/-- Every join lane is vacant until the selected arm writes its complete vector.
    No default value (especially an invalid zero record) is fabricated. -/
def matchValue (eval : Expr → Emit Value) (guard : Site → Ty → Value → Emit Value)
    (keyword : Token) (value : Expr) (branches : Array (Token × Array Token × Token × Expr))
    (resultTy : Ty) : Emit Value := do
  let types ← env
  let records := types.resources.isEmpty && types.ownerTypes.isEmpty && types.privateCarriers.isEmpty
  let copyable := fun ty => types.isScalar ty ||
    (records && types.isRecord ty && (Ownership.coreType? types ty).isNone &&
      (types.recordWidths[ty.spelling]?).any (fun width => 0 < width && width ≤ 256))
  unless copyable resultTy do problem keyword.toSite "S_TYPE" "expected scalar or closed copyable record match result"
  let inputTy ← typeOf value
  let variants := arms types inputTy
  unless types.isOutcome inputTy && !variants.isEmpty &&
      variants.all (fun arm => arm.fields.all (fun f => copyable f.type)) do
    problem keyword.toSite "S_MATCH" "expected a checked copyable outcome"
  let width := types.width resultTy
  if width == 0 then problem keyword.toSite "S_TYPE" "match result has no word lanes"
  let result ← (Array.range width).mapM fun _ => slot
  let labels ← variants.mapM fun _ => fresh
  let done_ ← fresh
  let owners ← get
  let input := (← eval value).operands
  unless input.size == types.width inputTy do
    problem value.site "S_TYPE" "match scrutinee word width differs from its checked contract"
  unless sameOwners owners (← get) do
    problem value.site "S_RESOURCE" "scalar match scrutinee changed cleanup state"
  let before := (← get).bounds
  dispatch keyword.toSite input[0]! labels
  for (tag,names,arrow,expression) in branches do
    let some arm := variants.find? (·.tag == tag.text)
      | problem tag.toSite "S_MATCH" s!"unknown alternative {tag.text}"
    mark arrow.toSite labels[arm.ordinal]!
    modify fun b => {b with bounds := before, ownerFailure := owners.ownerFailure, ownerParent := owners.ownerParent, ownerScopes := owners.ownerScopes}
    discard <| withScope do
      bindFields names arm.fields input
      let raw ← eval expression
      unless raw.operands.size == width do
        problem expression.site "S_TYPE" "match arm word width differs from its checked contract"
      let selected ← guard arrow.toSite resultTy raw
      unless selected.operands.size == width do
        problem expression.site "S_TYPE" "guarded match arm word width differs from its checked contract"
      discard <| typed expression.site selected (kindOf types resultTy)
      assignWords arrow.toSite result selected.operands
      jump arrow.toSite done_
      pure true
    unless sameOwners owners (← get) do
      problem arrow.toSite "S_RESOURCE" "scalar match arm changed cleanup state"
    modify fun b => {b with ownerFailure := owners.ownerFailure, ownerParent := owners.ownerParent, ownerScopes := owners.ownerScopes}
  mark keyword.toSite done_
  unless sameOwners owners (← get) do
    problem keyword.toSite "S_RESOURCE" "scalar match join changed cleanup state"
  modify fun b => {b with bounds := before.afterWrite, ownerFailure := owners.ownerFailure, ownerParent := owners.ownerParent, ownerScopes := owners.ownerScopes}
  let kind := kindOf types resultTy
  let mut joined := Value.ofOperands result kind
  if resultTy == .named "Bool" then joined := {joined with upper := 1}
  else if let some domain := types.domain resultTy then
    if domain.lower ≥ 0 then joined := {joined with lower := domain.lower.toNat,upper := domain.upper.toNat}
  return joined

def statement? (eval : Expr → Emit Value) (stmts : Array Stmt → Emit Bool) (st : Stmt) : Emit (Option Bool) := do
  let types ← env
  match st with
  | .assignField name field rhs =>
    let some fn := (← read).fn | return none
    let home ← findVar name
    let some ty := home.type <|> fn.bindings[name.toSite.key]? | return none
    unless types.isRecord ty do return none
    let some part := (recordFields types ty).find? (·.name == field.text) | problem field.toSite "S_TYPE" "unknown replaced field"
    assignWords field.toSite (part.select home.operands) (← eval rhs).operands
    modify fun b => {b with bounds := b.bounds.afterWrite}
    return some true
  | .unpack _ names arg =>
    let ty ← typeOf arg
    unless types.isRecord ty do return none
    bindFields names (recordFields types ty) (← eval arg).operands
    return some true
  | .patternBind name names arg failure =>
    let ty ← typeOf arg
    let some arm := (arms types ty).find? (·.tag == name.text) | return none
    let result := (← eval arg).operands
    let success ← fresh; let no ← fresh
    emit name.toSite ["eq",result[0]!,toString arm.ordinal,"->",success,no]
    mark name.toSite no
    let before := (← get).bounds
    discard <| withScope (stmts failure)
    modify fun b => {b with bounds := before}
    mark name.toSite success; bindFields names arm.fields result
    return some true
  | .matchValue token arg branches =>
    let ty ← typeOf arg
    let variants := arms types ty
    if variants.isEmpty then return none
    let labels ← variants.mapM fun _ => fresh
    let result := (← eval arg).operands
    dispatch token.toSite result[0]! labels
    let done_ ← fresh
    let before := (← get).bounds
    let mut falls := false
    for (tag,names,body) in branches do
      let some arm := variants.find? (·.tag == tag.text) | problem tag.toSite "S_MATCH" s!"unknown alternative {tag.text}"
      mark tag.toSite labels[arm.ordinal]!
      modify fun b => {b with bounds := before}
      let alive ← withScope do
        bindFields names arm.fields result
        stmts body
      if alive then jump tag.toSite done_; falls := true
    if falls then mark token.toSite done_
    modify fun b => {b with bounds := before.afterWrite}
    return some falls
  | _ => return none

/-- Flatten the physical output of a selected package/provider edge. Callers supply
    its physical slots in logical payload order; padding and tag belong here. -/
def fromExit (ty : Ty) (exit : ExitProjection) (lanes : Std.HashMap String String) : Emit Value :=
  tagged ty exit.tag (exit.payload.map fun slot => lanes.get! slot)

/-- Publish to the declared output places of exactly the selected Core exit. -/
def returnSplit (s : Site) (ty : Ty) (value : Value) (exits : Array ExitProjection) : Emit Unit := do
  let cases := arms (← env) ty
  let labels ← cases.mapM fun _ => fresh
  dispatch s value.operand labels
  for out in exits do
    mark s labels[out.tag]!
    for (dst,src) in out.payload.zip value.tail do moveTo s dst src
    emit s ["return",if out.success then "ok" else "err"]

end Vive.Surface.Lowering.Aggregate
