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
  if let .integer domain := ty then guard domain.unrestricted
  return (spelling,name,ty)

/-- A variant tag gets its family from the expected type. A named record
    constructor can supply its own type when binding a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (types : TypeNames) (name : String)
    (expected : Option String) : Option (String × Option String) := do
  if let some ty := expected then
    if let .ok (record,_) := shapes.application (unanchored ty) then
      if let some shape := shapes.lookup? record then
        if (shape.case? name).isSome then return (ty,some name)
        if shape.isRecord && (name == "." || types.resolve name == record) then
          return (ty,none)
  let name := types.resolve name
  let .ok (record,_) := shapes.application name | none
  let shape ← shapes.lookup? record
  guard shape.isRecord
  return (name,none)

inductive ConstructorFields where
  | named (tag : Option String)
  | elements (count : Nat) (ty : String)

def contextualConstructor (name : String) := name == "." || name == "[]"

/-- Byte tables borrow each row into storage local to this declaration. -/
def Callables.descriptorTable? (calls : Callables) (ty : Option String) (e : Expr) : Option (String × List Expr) := do
  let .call {text := "[]", ..} items := e | none
  let type ← ty
  guard (calls.storageType? type == some (.slice .bytes))
  return (type,items.toList)

/-- A concrete array supplies the element type even through a local alias. -/
def constructorType? (shapes : RecordShapes) (calls : Callables) (name : String)
    (expected : Option String) : Option (String × ConstructorFields) := do
  if name != "[]" then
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

end Vive.Surface.Frame
