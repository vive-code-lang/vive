-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Arguments
import Vive.Surface.Frame.Expressions.Emit

/-! Construct records and arrays, retaining earlier fields if a later field refuses. -/

namespace Vive.Surface.Frame

/-- A variant tag gets its family from the expected type. A named record
    constructor can supply its own type when binding a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (types : TypeNames) (name : String)
    (expected : Option String) : Option (String × Option String) := do
  if let some ty := expected then
    if let .ok (record,_) := shapes.application ((ty.splitOn "@").head!) then
      if let some shape := shapes.lookup? record then
        if shape.alternatives.contains name then return (ty,some name)
        if shape.alternatives.isEmpty && shape.hostName.isNone && shape.aliasAtom.isNone && shape.indexed.isNone && (name == "." || types.resolve name == record) then
          return (ty,none)
  let name := types.resolve name
  let .ok (record,_) := shapes.application name | none
  let shape ← shapes.lookup? record
  guard (shape.alternatives.isEmpty && shape.hostName.isNone && shape.aliasAtom.isNone && shape.indexed.isNone)
  return (name,none)

inductive ConstructorFields where
  | named (tag : Option String)
  | elements (count : Nat) (ty : String)

/-- A concrete array supplies the element type even through a local alias. -/
def constructorType? (shapes : RecordShapes) (calls : Callables) (name : String)
    (expected : Option String) : Option (String × ConstructorFields) := do
  if let some (ty, tag) := namedConstructor? shapes calls.nominals name expected then
    return (ty, .named tag)
  guard (name == ".")
  let ty ← expected
  let .array n elem ← calls.storageType? ty | none
  return (ty, .elements n elem.spelling)

def movedField? : Expr → Option Token
  | .unary op (.name src) => if op.text == "move" then some src else none
  | _ => none

/-- Fresh fields of an unscoped value have separate homes and hold no loans
    on the destination. Publish them together after the last field succeeds. -/
def constructorDestination? (ty : String) (expected dest : Option String) (moves : Bool) : Option String :=
  if expected == some ty && !ty.contains '@' && !moves then dest else none

namespace Expressions

/-- A later operand can refuse while earlier unnamed fields are live.
    Packing transfers them all and ends their temporary cleanup. -/
private def stageFields (build : Compile (List String)) : Compile (List String) := do
  let enclosing := (← get).closing
  let operands ← build
  modify fun s => {s with closing := enclosing}
  return operands

private def retainField (s : Site) (ty value : String) : Compile String := do
  let ctx ← get
  unless ctx.calls.canForget ctx.shapes ty do
    closeOnExit s ["drop",value] false
  return value

partial def zeroField (s : Site) (layout : ZeroShape) (dest : Option String := none) : Compile String := do
  let out ← if let some dst := dest then pure dst else freshSlot layout.ty
  match layout with
  | .scalar _ k =>
    let init := match k with
      | .boolean => ["bool-set",out,"false"]
      | .fp _ => ["fp.from_bits",out,"0"]
      | .word => ["set",out,"0"]
      | _ => ["int.set",out,"0"]
    emit s init
  | .factory _ ctor => emit s ["call",ctor,out,"?"]
  | .store _ kind => emit s [kind ++ ".init",out,"0","?"]
  | .array _ child => emit s ["array.fill",out,← zeroField s child]
  | .freshArray ty child =>
    let storage := "array<" ++ ty ++ ",prefix>"
    let cursor ← freshSlot storage
    let again ← freshLabel
    emit s ["array.begin",cursor]
    mark s again
    discard <| stageFields do
      discard <| retainField s storage cursor
      let item ← retainField s child.ty (← zeroField s child)
      emit s ["prefix.put",cursor,item,"?"]
      return []
    emit s ["array.close",out,cursor,"else",again]
  | .record _ members =>
    let operands ← stageFields <| members.mapM fun child => do
      retainField s child.ty (← zeroField s child)
    emit s (["pack",out] ++ operands)
  return out

/-- Evaluate fields from left to right before packing. A named moved field
    stays in its source until every fallible operand has succeeded. -/
def construct? (evalField : Expr → String → Bool → Compile String)
    (t : Token) (args : Array Expr) (expected : Option String)
    (dest : Option String) (checked : Bool) : Compile (Option String) := do
  let ctx ← get
  let some (ty,layout) := constructorType? ctx.shapes ctx.calls t.text expected | do
    if t.text == "." then problem t ".(...) needs an expected record type or fixed array type"
    return none
  let (tag,items) ← match layout with
    | .named tag =>
      let (fields,defaults) ← liftM <| ctx.shapes.constructorFields ty tag
      let target := constructorCall? defaults
      let args ← match constructorOperands t.toSite defaults fields args.toList id (fun _ e => e) id with
        | .ok xs => pure xs
        | .error msg => problem t msg
      let args ← if args.any rangeArgument then expandArguments t args fields (·.1) (target := target)
        else pure args
      unless args.length == fields.length do problem t "wrong number of record fields"
      pure (tag, args.zip (fields.map Prod.snd))
    | .elements n elem =>
      unless args.size == n && !args.any rangeArgument do problem t s!"{ty} requires {n} positional elements"
      pure (none, args.toList.map (·, elem))
  let operands ← stageFields <| items.mapM fun (arg,fieldType) => do
    if let some src := movedField? arg then return ← resolve src.text
    let field ← freshSlot fieldType
    discard <| evalField arg field (checked && tag.isNone)
    retainField arg.site fieldType field
  let moves := items.any fun (arg,_) => (movedField? arg).isSome
  let target := constructorDestination? ty expected dest moves
  let result ← target.elim (freshSlot ty) pure
  let head := match tag with
    | none => ["pack",result]
    | some name => ["inject",result,name]
  emit t.toSite (head ++ operands)
  let some dst := dest | return some result
  if result != dst then emit t.toSite ["move",result,dst]
  return some dst

end Expressions

end Vive.Surface.Frame
