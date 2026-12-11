-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage

/-! Resolve constructor and destination types for lowering and source correspondence. -/
namespace Vive.Surface.Frame

/-- A variant tag gets its family from the expected type. A named record
    constructor can supply its own type when binding a fresh local. -/
private def namedConstructor? (shapes : RecordShapes) (types : TypeNames) (name : String)
    (expected : Option String) : Option (String × Option String) := do
  if let some ty := expected then
    if let .ok (record,_) := shapes.application (unanchored ty) then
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

end Vive.Surface.Frame
