-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric

/-! Resolve constructor and destination types for lowering and source correspondence. -/
namespace Vive.Surface.Frame

def RecordShapes.acceptsBits (shapes : RecordShapes) (name : String) :=
  match shapes.bitType? name with
  | some (.integer domain) => domain.storage.unrestricted
  | some _ => true
  | none => false

/-- A local receiver shadows a type. A statement fragment's literal
    uses its defining scope even when the caller has a namesake place. -/
def RecordShapes.encoding? (shapes : RecordShapes) (calls : Callables)
    (token : Token) (owner : String) (place : Bool) : Option String := do
  guard (!place || (calls.owner? token.toSite).any (·.inputs?.isSome))
  (calls.appliedAt? token owner).filter shapes.acceptsBits

def RecordShapes.bitConstructor? (shapes : RecordShapes) (token : Token) : Option (String × Core.Ty) := do
  let .fromBits name := token.role | none
  return (name,← shapes.bitType? name)

structure NamedConstructor where
  family : String
  /-- The caller's type name, if the constructor supplies one. -/
  written? : Option String
  shape : RecordShape
  args : List String
  tag : Option String

/-- A family qualifier identifies the declaration of a tag. As on a
    qualified call, explicit type arguments follow the complete name. -/
private def qualifiedCase? (shapes : RecordShapes) (typeName : String → Option String) (name : String) :
    Option (String × NamedConstructor) := do
  let (owner,tag,specialization) ← qualifiedMember? name
  let ty ← typeName (owner ++ specialization)
  let .ok (family,args) := shapes.application ty | none
  let shape ← shapes.lookup? family
  guard (shape.layout matches .variant _)
  return (ty,⟨family,some owner,shape,args,some tag⟩)

/-- A bare case belongs to the receiving variant. Quotes select lexical declarations. -/
def contextualCase? (shapes : RecordShapes) (t : Token) (expected : Option String) :
    Option (String × NamedConstructor) := do
  let ty ← expected
  guard !(t.role matches .intrinsic | .declared ..)
  let name := t.operandName.text
  let key := unanchored ty
  let (family,args) ← if key.back == '>' then (shapes.application key).toOption else some (key,[])
  let shape ← shapes.lookup? family
  guard (shape.case? name).isSome
  return (ty,⟨family,none,shape,args,some name⟩)

/-- A bare tag or contextual constructor uses the destination's type.
    A named record or qualified case can introduce a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (typeName : String → Option String) (name : String)
    (expected : Option String) : Option (String × NamedConstructor) := do
  if let some ty := expected then
    if let .ok (record,args) := shapes.application (unanchored ty) then
      if let some shape := shapes.lookup? record then
        if shape.isRecord && (name == "." || typeName name == some record) then
          let spelling := if name == "." then none else some name
          return (ty,⟨record,spelling,shape,args,none⟩)
  if let some ty := typeName name then
    if let .ok (record,args) := shapes.application ty then
      if let some shape := shapes.lookup? record then
        if shape.isRecord then return (ty,⟨record,some (Source.Targets.name name),shape,args,none⟩)
  qualifiedCase? shapes typeName name

inductive ConstructorFields where
  | named (record : NamedConstructor)
  | elements (count : Option Nat) (ty : Core.Ty)
  | byteTable

/-- Core requires one nested position in `anchored Root via field`. -/
def ConstructorFields.wrapsPosition (layout : ConstructorFields) : Bool :=
  layout matches .named { shape := { anchor := .single (some _), .. }, .. }

/-- A call supplies its own slot tied to the actual field borrow. -/
def ConstructorFields.positionResult (layout : ConstructorFields) (arg : Expr) : Bool :=
  layout.wrapsPosition && (arg matches .call .. | .propagate ..)

def NamedConstructor.needsInference (c : NamedConstructor) :=
  c.args.isEmpty && !c.shape.parameters.isEmpty

/-- Aliases can rename a family and reorder its parameters. The destination
    supplies arguments only for a complete match of the underlying type. -/
private def NamedConstructor.contextArgs? (c : NamedConstructor) (shapes : RecordShapes)
    (calls : Callables) (ty expected : String) : Option (List String) := do
  -- Unfolding an alias can erase a parameter unused in its body.
  if c.needsInference then
    if let .ok (name,args) := shapes.application (unanchored expected) then
      if name == c.family then return args
  let target ← calls.storageType? expected
  if !c.needsInference then
    guard (calls.storageType? ty == some target)
    return c.args
  let formal ← (calls.typeScope.resolveApp [] c.family (c.shape.parameters.map Core.Ty.var)).toOption
  let bindings ← formal.receiverBindings? target
  c.shape.parameters.mapM fun p => (bindings.lookup p).map calls.spelling

def contextualConstructor (name : String) := name == "." || name == "[]"

/-- An array fixes the element count. A shared input borrows an array
    whose count comes from the written list. -/
def constructorType? (shapes : RecordShapes) (calls : Callables) (token : Token)
    (expected : Option String) : Option (String × ConstructorFields) := do
  guard !(token.role matches .fromBits _)
  let name := token.text
  if name != "[]" then
    if let some (ty,record) := contextualCase? shapes token expected then return (ty,.named record)
    if let some (ty, record) := namedConstructor? shapes (calls.appliedAt? token) name expected then
      if let some target := expected then
        if ty != target && (record.needsInference || record.tag.isSome || !(record.shape.anchor matches .ordinary)) then
          if let some args := record.contextArgs? shapes calls ty target then
            return (target, .named {record with args})
      return (ty, .named record)
    guard (name == ".")
  let ty ← expected
  let storage ← calls.storageType? ty
  if let .array n elem := storage then return (ty, .elements (some n) elem)
  guard (name == "[]")
  match storage with
  | .slice .bytes => return (ty, .byteTable)
  | .slice elem | .view false elem | .ref (.array _ elem) => return (ty, .elements none elem)
  | .bytes | .packedBytes false _ => return (ty, .elements none .octet)
  | _ => none

/-- A typed choice lends one array when every arm packs the same
    number of elements. The whole choice then owns its disposal. -/
def choiceHome? (shapes : RecordShapes) (calls : Callables) (context dest : Option String)
    (e : Expr) : Option String := do
  let ty ← context
  let (layout,n) ← arms e none
  if let (.elements none elem, some count) := (layout, n) then
    return calls.spelling (.array count elem)
  guard dest.isNone
  return ty
where
  -- Resolve the receiver at the first constructor. An existing slot
  -- already types its arms unless it needs an array to lend.
  arms : Expr → Option ConstructorFields → Option (ConstructorFields × Option Nat)
    | .call {text := "if word", ..} ⟨[_,yes,no]⟩, known => do
      let (layout,n) ← arms yes known
      let (_,m) ← arms no (some layout)
      return (layout, if n == m then n else none)
    | .propagate _ x, known => arms x known
    | .call t xs, known => do
      let list := t.text == "[]" && !xs.isEmpty
      guard (list || (dest.isNone && t.text == "."))
      let layout ← known <|> (constructorType? shapes calls t context).map Prod.snd
      guard (dest.isNone || layout matches .elements none _)
      return (layout, if list then some xs.size else none)
    | _, _ => none

/-- A move stays in its source until publication if it names a slot.
    An opened projection also has a slot. An unopened wrapper must
    still be unpacked as an expression. -/
def movedField? (place : String → String) (e : Expr) : Option Token := do
  let .unary op arg := e | none
  guard (op.text == "move")
  if let .name src := arg then return src
  let (.name src,fields) := fieldPath arg | none
  let path := ".".intercalate (src.text :: fields)
  guard (!(place path).contains '.')
  return {src with text := path}

/-- Publish after the last field succeeds. Fresh unscoped fields have
    separate homes. A wrapper's sole child holds a view of its root's
    field, so it also has a home distinct from the destination. -/
def ConstructorFields.destination? (layout : ConstructorFields) (ty : String)
    (expected dest : Option String) (moves : Bool) : Option String :=
  if expected == some ty && !moves && (!ty.contains '@' || layout.wrapsPosition) then dest else none

end Vive.Surface.Frame
