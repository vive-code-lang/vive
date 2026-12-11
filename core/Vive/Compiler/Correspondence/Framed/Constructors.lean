-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallInputs

/-! Constructor payloads follow declared field order. A moved place
    supplies its original slot until packing transfers custody. Other
    fields obtain their own typed slots before the next expression. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)

def stageOperands (build : Read α) : Read α := do
  let enclosing := (← get).scope
  let operands ← build
  modify fun s => {s with scope.closing := enclosing.closing, scope.rescue := enclosing.rescue,
                          scope.retry := enclosing.retry}
  return operands

private def retainField (s : Site) (ty out : String) : Read String := do
  let ctx ← read
  unless ctx.calls.canForget ctx.source.environment.shapes ty do
    register s ["drop",out] false
  return out

def zero (s : Site) (layout : Surface.Frame.ZeroShape) (dst : Option String := none) : Read String := do
  let out ← if let some name := dst then pure name else temporary layout.ty
  match layout with
  | .scalar _ .boolean => effect s "bool-set" [out,"false"]
  | .scalar _ (.fp _) => effect s "fp.from_bits" [out,"0"]
  | .scalar _ .word => effect s "set" [out,"0"]
  | .scalar .. => effect s "int.set" [out,"0"]
  | .factory _ ctor => effect s "call" [ctor,out] .propagate
  | .store _ kind => effect s (kind ++ ".init") [out,"0"] .propagate
  | .array _ elem => effect s "array.fill" [out,← zero s elem]
  | .freshArray ty child =>
    let storage := "array<" ++ ty ++ ",prefix>"
    let cursor ← temporary storage
    let again ← label
    effect s "array.begin" [cursor]
    mark s again
    stageOperands do
      discard <| retainField s storage cursor
      let item ← retainField s child.ty (← zero s child)
      effect s "prefix.put" [cursor,item] .propagate
    effect s "array.close" [out,cursor] (.otherwise again)
  | .record _ members =>
    let fields ← stageOperands <| members.mapM fun child => do
      retainField s child.ty (← zero s child)
    effect s "pack" (out :: fields)
  return out
termination_by sizeOf layout

private def payload (arg : Input) (ty : String) (checked : Bool) : Read String := do
  if let some src := Surface.Frame.movedField? arg.term then return ← name src.text
  let out ← temporary ty
  discard <| arg.payload out checked
  retainField arg.term.site ty out

private def fieldHints (ctx : Context) (s : Environment) : Surface.Frame.FieldHints Read Input :=
  let shapes := ctx.source.environment.shapes
  let lookup := fun n => shapes.placeType? s.types (s.scope.names.place n)
  ⟨ctx.calls,fun arg => shapes.placeEvidence lookup arg.term,(·.typeHint true)⟩

def arrayType (args : List Input) : Read String := do
  (fieldHints (← read) (← get)).arrayType args

def recordItems (site : Site) (args : List Input) (ty : String) (record : Surface.Frame.NamedConstructor) :
    Read (String × List (Input × String)) := do
  let ctx ← read
  let s ← get
  let expand := fun fields defaults => do
    let target := Surface.Frame.constructorCall? defaults
    let args ← liftM (Input.grouped (inputGroups ctx) target args fields (·.1) (fun _ _ => "") (visibleInput s))
    let args ← liftM (Input.constructorOperands site defaults fields args)
    let args ← if let some gap := args.find? (fun x => x.spelling == "..") then do
      let field ← liftM <| Input.inferred s.scope.fieldNames (sourceFields ctx s) args gap.term.site target (visibleInput s)
      liftM (forwarded (Input.positional args) (fields.map fun f => field f.1 (fun _ => "") true) Input.spelling)
      else pure args
    unless fields.length = args.length do throw "wrong number of constructor fields"
    pure args
  record.prepare ty (fieldHints ctx s) expand

def construct? (site : Site) (key : String) (args : List Input)
    (expected dst : Option String) (checked := false) : Read (Option String) := do
  let expected := (← dst.mapM typeOf).join <|> expected
  let expected ← if key == "[]" && expected.isNone then some <$> arrayType args else pure expected
  let some (ty, layout) ← constructorType? key expected | do
    if Surface.Frame.contextualConstructor key then throw s!"unknown value constructor '{key}'"
    return none
  let (ty, tag, items) ← match layout with
    | .named record =>
      let (ty,items) ← recordItems site args ty record
      pure (ty,record.tag,items)
    | .elements n elem =>
      unless args.length = n ∧ args.all (fun x => !Surface.Frame.rangeArgument x.term) do
        throw "expected one positional expression for each array element"
      pure (ty,none, args.map (·, elem))
  let places ← stageOperands <| items.mapM fun (arg, element) => payload arg element checked
  let moves := items.any fun (arg,_) => (Surface.Frame.movedField? arg.term).isSome
  let target := Surface.Frame.constructorDestination? ty expected dst moves
  let x ← target.elim (temporary ty) pure
  match tag with
  | none => effect site "pack" (x :: places)
  | some label => effect site "inject" (x :: label :: places)
  let some out := dst | return some x
  if x != out then effect site "move" [x, out]
  return some out

end Vive.Compiler.Correspondence.Framed
