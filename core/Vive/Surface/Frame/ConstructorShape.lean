-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Variables
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric

/-! Resolve constructor and destination types for lowering and source correspondence. -/
namespace Vive.Surface.Frame

/-- Resolve the written type through the same file scope as an annotation.
    Keep its lexical name available for value receiver lookup. -/
def RecordShapes.bitConstructor? (shapes : RecordShapes) (calls : Callables)
    (target : String) : Option (String × String × Core.Ty) := do
  if target == "literal f32" then return (target,"f32",.fp .binary32)
  if target == "literal f64" then return (target,"f64",.fp .binary64)
  guard (target.endsWith ".from_bits")
  let [spelling,_] := target.splitOn "." | none
  guard (!calls.parameters.contains spelling)
  let name := calls.nominals.resolve spelling
  let ty ← shapes.bitType? name
  if let .integer domain := ty then guard domain.unrestricted
  return (spelling,name,ty)

structure NamedConstructor where
  name : String
  shape : RecordShape
  args : List String
  tag : Option String

/-- A family qualifier identifies the declaration of a tag. As on a
    qualified call, explicit type arguments follow the complete name. -/
private def qualifiedCase? (shapes : RecordShapes) (types : TypeNames) (name : String) :
    Option (String × NamedConstructor) := do
  let (owner,tag,specialization) ← qualifiedMember? name
  let ty := types.annotation (owner ++ specialization)
  let .ok (family,args) := shapes.application ty | none
  let shape ← shapes.lookup? family
  guard (shape.layout matches .variant _)
  return (ty,⟨family,shape,args,some tag⟩)

/-- A bare tag or contextual constructor uses the destination's type.
    A named record or qualified case can introduce a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (types : TypeNames) (name : String)
    (expected : Option String) : Option (String × NamedConstructor) := do
  if let some ty := expected then
    if let .ok (record,args) := shapes.application (unanchored ty) then
      if let some shape := shapes.lookup? record then
        if (shape.case? name).isSome then return (ty,⟨record,shape,args,some name⟩)
        if shape.isRecord && (name == "." || types.resolve name == record) then
          return (ty,⟨record,shape,args,none⟩)
  let ty := types.annotation name
  if let .ok (record,args) := shapes.application ty then
    if let some shape := shapes.lookup? record then
      if shape.isRecord then return (ty,⟨record,shape,args,none⟩)
  qualifiedCase? shapes types name

inductive ConstructorFields where
  | named (record : NamedConstructor)
  | elements (count : Nat) (ty : String)

def NamedConstructor.needsInference (c : NamedConstructor) :=
  c.args.isEmpty && !c.shape.parameters.isEmpty

/-- Aliases can rename a family and reorder its parameters. The destination
    supplies arguments only for a complete match of the underlying type. -/
private def NamedConstructor.contextArgs? (c : NamedConstructor) (calls : Callables)
    (ty expected : String) : Option (List String) := do
  let target ← calls.storageType? expected
  if !c.needsInference then
    guard (calls.storageType? ty == some target)
    return c.args
  let formal ← (calls.typeScope.resolveApp [] c.name (c.shape.parameters.map Core.Ty.var)).toOption
  let bindings ← formal.receiverBindings? target
  c.shape.parameters.mapM fun p => (bindings.lookup p).map Core.Ty.spelling

/-- A place has a declared type before evaluation. Other operands can
    supply their ordinary expression type if no place fixes the context. -/
structure FieldHints (m : Type → Type) (α : Type) where
  calls : Callables
  term : α → Expr
  declared : Expr → Option String
  ordinary : α → m String

private def FieldHints.literal (h : FieldHints m α) (value : α) : Bool :=
  let e := h.term value
  integerAtom e || (decimalAtom? e).isSome

/-- Every position in a fixed array has the same type. A known place
    supplies that type to literals and nested constructors. -/
def FieldHints.arrayType {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (h : FieldHints m α) (values : List α) : m String := do
  let known := values.filterMap (h.declared ∘ h.term)
  let types ← if known.isEmpty then do
    let peers := values.filter fun v => !h.literal v
    (if peers.isEmpty then values else peers).mapM h.ordinary
    else pure known
  let resolve : Except String String := do
    let first :: rest := types | throw "a fixed array needs at least one element"
    let scope ← h.calls.aliasScope.elim (pure {}) (·.get)
    let element ← scope.resolve h.calls.parameters (unanchored first)
    if element.isByteView then throw "declare a local bytes[] table to borrow byte rows"
    for next in rest do
      if first == next then continue
      let other ← scope.resolve h.calls.parameters (unanchored next)
      unless element == other do
        throw s!"declare an array type for elements of both '{element.spelling}' and '{other.spelling}'"
    return (Core.Ty.array values.length element).spelling
  liftM resolve

/-- Match declared places by the same structural rule as a generic call.
    Fields still missing type arguments use their ordinary expression types.
    Read no operands and leave a literal's type to a sibling when possible. -/
private def NamedConstructor.infer {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (c : NamedConstructor) (h : FieldHints m α) (fields : List (String × String))
    (values : List α) : m (List Core.Ty) := do
  let calls := h.calls
  let scope ← liftM <| calls.aliasScope.elim (pure {}) (·.get)
  let bind := fun bindings formal ty => do
    let actual ← scope.resolve calls.parameters (unanchored ty)
    Core.Check.inferCallBinding c.name bindings formal actual
  let mut bindings := []
  let mut computed := #[]
  let mut literals := #[]
  for ((_,f),value) in fields.zip values do
    let formal ← liftM <| scope.resolve c.shape.parameters (unanchored f)
    if let some ty := h.declared (h.term value) then
      bindings ← liftM <| bind bindings formal ty
    else if h.literal value then literals := literals.push (formal,value)
    else computed := computed.push (formal,value)
  for peers in [computed, literals] do
    let known := bindings
    for (formal,value) in peers do
      if (Core.TypeGrowth.variables formal).any (fun (p,_) => (known.lookup p).isNone) then
        bindings ← liftM <| bind bindings formal (← h.ordinary value)
  liftM <| c.shape.parameters.mapM (m := Except String) fun p => do
    let some t := bindings.lookup p
      | throw s!"cannot infer '{p}' for '{c.name}'. Declare the result type or supply type arguments"
    return t

private def NamedConstructor.fieldCountError (c : NamedConstructor) (fields : List (String × String))
    (supplied : Nat) : String :=
  let name := c.name ++ (c.tag.map ("." ++ ·)).getD ""
  let unit := if fields.length == 1 then "field" else "fields"
  let missing := (fields[supplied]?.map fun f => s!". Missing '{f.1}'").getD ""
  s!"'{name}' expects {fields.length} {unit}, found {supplied}{missing}"

/-- Expand by declared field name before specializing the field types.
    Neither specialization nor inference evaluates a field or its index. -/
@[inline] def NamedConstructor.prepare {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (c : NamedConstructor) (ty : String) (hints : FieldHints m α)
    (expand : List (String × String) → List (String × Int) → m (List α)) :
    m (String × List (α × String)) := do
  let fields ← liftM <| c.shape.fields c.name c.tag
  let values ← expand fields c.shape.constructorDefaults
  unless values.length == fields.length do
    liftM (.error (c.fieldCountError fields values.length) : Except String Unit)
  let (ty,args) ← if c.needsInference then do
    let args ← c.infer hints fields values
    pure ((Core.Ty.named c.name args).spelling,args.map Core.Ty.spelling)
    else pure (ty,c.args)
  let bindings ← liftM <| bindTypeArguments c.name c.shape.parameters args
  let fields ← liftM <| specializeFields bindings fields
  return (ty,values.zip (fields.map Prod.snd))

def contextualConstructor (name : String) := name == "." || name == "[]"

/-- A concrete array supplies the element type even through a local alias. -/
def constructorType? (shapes : RecordShapes) (calls : Callables) (name : String)
    (expected : Option String) : Option (String × ConstructorFields) := do
  if name != "[]" then
    if let some (ty, record) := namedConstructor? shapes calls.nominals name expected then
      if let some target := expected then
        if ty != target && (record.needsInference || record.tag.isSome || record.shape.anchored) then
          if let some args := record.contextArgs? calls ty target then
            return (target, .named {record with args})
      return (ty, .named record)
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

end Vive.Surface.Frame
