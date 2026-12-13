-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Lexer
import Vive.Surface.Frame.TypeNames

/-! Place types shared by signature and body readers. -/
namespace Vive.Surface.Frame

export Source (ArithmeticMode)

def HeaderRoles.lookup (p : HeaderRoles) (name : String) := p.named[name]? <|> p.defaultType

def PlaceTypes.bindType (p : PlaceTypes) (ty : Option String) :=
  if p.parameters.isEmpty then ty else ty.map (TypeNames.instantiate p.parameters)

def PlaceTypes.lookup (p : PlaceTypes) (name : String) := p.bindType (p.toHeaderRoles.lookup name)

def PlaceTypes.named? (p : PlaceTypes) (name : String) := p.bindType p.named[name]?

/-- Read a shared role before its consuming procedure declares type parameters. -/
def deferred (lookup : TypeLookup) : TypeLookup :=
  {lookup with name? := fun site n => lookup site n <|> TypeNames.variable? n}

namespace Logical

def typeWord (stop : List String) : Parse String := do
  let start ← get
  let raw ← typeOperand (parseWord stop)
  let ty := TypeNames.expandNotation (← typeSpelling (boundWord start (← get).pos raw))
  return TypeNames.instantiate start.typeParams ty

end Logical
end Vive.Surface.Frame
