-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Variables
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.ConstructorShape

/-! Operand types before evaluation, shared by calls and constructors. -/
namespace Vive.Surface.Frame

/-- A place has a declared type before evaluation. Other operands can
    supply their ordinary expression type if no place fixes the context. -/
structure OperandHints (m : Type → Type) (α : Type) where
  calls : Callables
  shapes : RecordShapes
  term : α → Expr
  declared : Expr → Option String
  ordinary : α → m String

/-- A literal row has no independent element type until one of its
    elements or the surrounding constructor supplies one. -/
private def contextualLiteral : Expr → Bool
  | .call t args | .propagate _ (.call t args) =>
    t.text == "." || contextualInteger (.call t args) || (t.text == "[]" && args.attach.all fun elt => contextualLiteral elt.1)
  | e => contextualInteger e || (decimalAtom? e).isSome
decreasing_by
  all_goals
    have := Array.sizeOf_lt_of_mem elt.2
    simp_wf
    omega

private def OperandHints.literal (h : OperandHints m α) (value : α) :=
  contextualLiteral (h.term value)

/-- A known place or computed value supplies the type of the other
    elements. Shared octet views make a local table of byte descriptors. -/
def OperandHints.arrayType {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (h : OperandHints m α) (values : List α) : m String := do
  let known := values.filterMap (h.declared ∘ h.term)
  let types ← if known.isEmpty then do
    let peers := values.filter fun v => !h.literal v
    (if peers.isEmpty then values else peers).mapM h.ordinary
    else pure known
  let resolve : Except String String := do
    let first :: rest := types | throw "a fixed array needs at least one element"
    let scope ← h.calls.aliasScope.elim (pure {}) (·.get)
    let elementType := fun spelling => do
      let ty ← scope.resolve h.calls.parameters (unanchored spelling)
      if ty.isByteView && ty != .bytes then throw "a byte table needs an immutable bytes view for each row"
      return if ty matches .slice .octet | .view false .octet then Core.Ty.bytes else ty
    let element ← elementType first
    for next in rest do
      if first == next then continue
      let other ← elementType next
      unless element == other do
        throw s!"declare an array type for elements of both '{element.spelling}' and '{other.spelling}'"
    if element == .bytes then return "slice<bytes>"
    return (Core.Ty.array values.length element).spelling
  liftM resolve

private def NamedConstructor.spelling (c : NamedConstructor) :=
  (c.written? <|> c.tag).getD ".(...)"

/-- Match declared places by the same structural rule as a generic call.
    Fields still missing type arguments use their ordinary expression types.
    Read no operands and leave a literal's type to a sibling when possible. -/
private def NamedConstructor.infer {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (c : NamedConstructor) (h : OperandHints m α) (fields : List (String × String))
    (values : List α) : m (List Core.Ty) := do
  let calls := h.calls
  let scope ← liftM <| calls.aliasScope.elim (pure {}) (·.get)
  let bind := fun bindings formal ty => do
    let actual ← scope.resolve calls.parameters (unanchored ty)
    Core.Check.inferCallBinding c.spelling bindings formal actual
  let mut bindings := []
  let mut computed := #[]
  let mut literals := #[]
  for ((_,f),value) in fields.zip values do
    let formal ← liftM <| scope.resolve c.shape.parameters (unanchored f)
    if let some ty := h.declared (h.term value) then
      bindings ← liftM <| bind bindings formal ty
    else if h.literal value then literals := literals.push (formal,value)
    else computed := computed.push (formal,value)
  -- Keep checking peers of equal priority against one another.
  -- Later groups can fill only the parameters still missing.
  for peers in [computed, literals] do
    let known := bindings
    for (formal,value) in peers do
      if (Core.TypeGrowth.variables formal).any (fun (p,_) => (known.lookup p).isNone) then
        bindings ← liftM <| bind bindings formal (← h.ordinary value)
  liftM <| c.shape.parameters.mapM (m := Except String) fun p => do
    let some t := bindings.lookup p
      | throw s!"cannot infer '{p}' for '{c.spelling}'. Declare the result type or supply type arguments"
    return t

private def NamedConstructor.fieldCountError (c : NamedConstructor) (fields : List (String × String))
    (supplied : Nat) : String :=
  let name := match c.written?,c.tag with
    | some owner, some tag => owner ++ "." ++ tag
    | _,_ => c.spelling
  let unit := if fields.length == 1 then "field" else "fields"
  let missing := (fields[supplied]?.map fun f => s!". Missing '{f.1}'").getD ""
  s!"'{name}' expects {fields.length} {unit}, found {supplied}{missing}"

/-- Expand by declared field name before specializing the field types.
    Neither specialization nor inference evaluates a field or its index. -/
@[inline] def NamedConstructor.prepare {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (c : NamedConstructor) (ty : String) (hints : OperandHints m α)
    (expand : List (String × String) → List (String × Int) → m (List α)) :
    m (String × List (α × String)) := do
  let fields ← liftM <| c.shape.fields c.spelling c.tag
  let defaults := c.shape.constructorDefaults
  let defaults := match c.tag with
    | none => defaults
    | some tag => defaults.filterMap fun (k,n) =>
      (k.dropPrefix? (tag ++ ".")).map fun field => (field.toString,n)
  let values ← expand fields defaults
  unless values.length == fields.length do
    liftM (.error (c.fieldCountError fields values.length) : Except String Unit)
  let (ty,args) ← if c.needsInference then do
    let args ← c.infer hints fields values
    pure ((Core.Ty.named c.family args).spelling,args.map Core.Ty.spelling)
    else pure (ty,c.args)
  let bindings ← liftM <| bindTypeArguments c.spelling c.shape.parameters args
  let fields ← liftM <| specializeFields bindings fields
  return (ty,values.zip (fields.map Prod.snd))

/-- Read declared places and destinations first. For a literal whose
    type is still open, inspect only computed peers that use that parameter. -/
def OperandHints.nestedHints {m : Type → Type} [Monad m] (h : OperandHints m α)
    (c : Callable) (args : List α) (results : List (Option String)) : m (Std.HashMap String String) := do
  let inputs := c.inputs.zip args
  unless inputs.any (fun (f,x) => c.needsContext h.shapes f (h.term x) && (c.inputHint f).isNone) do return {}
  let mut known := #[]
  for (f,x) in inputs do
    if let some ty := h.declared (h.term x) then known := known.push (f,ty)
  for (f,ty?) in c.successResults.zip results do
    if let some ty := ty? then known := known.push (f,ty)
  let mut resolved := c
  unless known.isEmpty do
    let .ok instance_ := h.calls.inferStorage c known | return {}
    resolved := instance_
  unless resolved.typeParams.isEmpty do
    let literalTypes := (resolved.inputs.zip args).filterMap fun (f,x) =>
      if h.literal x then f.type else none
    let wanted := resolved.typeParams.filter fun p => literalTypes.any (needsTypeArgument [p])
    unless wanted.isEmpty do
      for (f,x) in inputs do
        if !h.literal x && f.type.any (needsTypeArgument wanted) && (h.declared (h.term x)).isNone then
          known := known.push (f, ← h.ordinary x)
      let .ok instance_ := h.calls.inferStorage c known | return {}
      resolved := instance_
  let mut hints := {}
  for (f,x) in resolved.inputs.zip args do
    if resolved.needsContext h.shapes f (h.term x) then
      if let some ty := resolved.inputHint f then hints := hints.insert f.name ty
  return hints

/-- Inspect a producer's result before evaluating its operands.
    Contextual literals can take their type from a later operand. -/
def OperandHints.producedType? {m : Type → Type} [Monad m] (h : OperandHints m α)
    (callee : Callable) (arguments : m (List α)) : m (Option String) := do
  let mut c := callee
  unless c.typeParams.isEmpty do
    let mut typed := #[]
    let mut literals := #[]
    for (f,x) in c.inputs.zip (← arguments) do
      let row := (f, ← h.ordinary x)
      if h.literal x then literals := literals.push row else typed := typed.push row
    let .ok instance_ := h.calls.inferExpression c (typed ++ literals) none | return none
    c := instance_
  let [out] := c.successResults | return none
  return out.type <|> c.frame.resultType out.name

end Vive.Surface.Frame
