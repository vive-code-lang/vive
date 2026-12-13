-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  if let .integer domain := ty then guard domain.storage.unrestricted
  return (spelling,name,ty)

structure NamedConstructor where
  family : String
  /-- The caller's type name, if the constructor supplies one. -/
  written? : Option String
  shape : RecordShape
  args : List String
  tag : Option String

/-- A family qualifier identifies the declaration of a tag. As on a
    qualified call, explicit type arguments follow the complete name. -/
private def qualifiedCase? (shapes : RecordShapes) (typeName : String → String) (name : String) :
    Option (String × NamedConstructor) := do
  let (owner,tag,specialization) ← qualifiedMember? name
  let ty := typeName (owner ++ specialization)
  let .ok (family,args) := shapes.application ty | none
  let shape ← shapes.lookup? family
  guard (shape.layout matches .variant _)
  return (ty,⟨family,some owner,shape,args,some tag⟩)

/-- A bare tag or contextual constructor uses the destination's type.
    A named record or qualified case can introduce a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (typeName : String → String) (name : String)
    (expected : Option String) : Option (String × NamedConstructor) := do
  if let some ty := expected then
    if let .ok (record,args) := shapes.application (unanchored ty) then
      if let some shape := shapes.lookup? record then
        if (shape.case? name).isSome then return (ty,⟨record,none,shape,args,some name⟩)
        if shape.isRecord && (name == "." || typeName name == record) then
          let spelling := if name == "." then none else some name
          return (ty,⟨record,spelling,shape,args,none⟩)
  let ty := typeName name
  if let .ok (record,args) := shapes.application ty then
    if let some shape := shapes.lookup? record then
      if shape.isRecord then return (ty,⟨record,some (Source.Targets.name name),shape,args,none⟩)
  qualifiedCase? shapes typeName name

inductive ConstructorFields where
  | named (record : NamedConstructor)
  | elements (count : Nat) (ty : String)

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
  c.shape.parameters.mapM fun p => (bindings.lookup p).map Core.Ty.spelling

def contextualConstructor (name : String) := name == "." || name == "[]"

/-- A concrete array supplies the element type even through a local alias. -/
def constructorType? (shapes : RecordShapes) (calls : Callables) (token : Token)
    (expected : Option String) : Option (String × ConstructorFields) := do
  let name := token.text
  if name != "[]" then
    let types := calls.nominalsAt token.toSite
    let typeName := fun spelling =>
      let root := Source.Targets.name spelling
      if root == spelling then types.annotation spelling
      else types.resolve root ++ calls.nominals.annotation (spelling.drop root.length)
    if let some (ty, record) := namedConstructor? shapes typeName name expected then
      if let some target := expected then
        if ty != target && (record.needsInference || record.tag.isSome || record.shape.anchored) then
          if let some args := record.contextArgs? shapes calls ty target then
            return (target, .named {record with args})
      return (ty, .named record)
    guard (name == ".")
  let ty ← expected
  let .array n elem ← calls.storageType? ty | none
  return (ty, .elements n elem.spelling)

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

/-- Fresh fields of an unscoped value have separate homes and hold no loans
    on the destination. Publish them together after the last field succeeds. -/
def constructorDestination? (ty : String) (expected dest : Option String) (moves : Bool) : Option String :=
  if expected == some ty && !ty.contains '@' && !moves then dest else none

end Vive.Surface.Frame
