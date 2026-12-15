-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Lexer
import Vive.Surface.Frame.TypeNames

/-! Place types shared by signature and body readers. -/
namespace Vive.Surface.Frame

export Source (ArithmeticMode)

def HeaderRoles.lookup (p : HeaderRoles) (name : String) := p.named[name]? <|> p.defaultType

/-- A contract without a colliding declaration uses just its free variables. -/
def PlaceTypes.shadowing (p : PlaceTypes) (params : List String) : TypeBindings :=
  if params.any p.nominals.contains then p.nominals else {}

def PlaceTypes.bindType (p : PlaceTypes) (ty : Option String) :=
  if p.parameters.isEmpty then ty else ty.map (TypeNames.instantiate p.nominals p.parameters)

def PlaceTypes.lookup (p : PlaceTypes) (name : String) := p.bindType (p.toHeaderRoles.lookup name)

def PlaceTypes.named? (p : PlaceTypes) (name : String) := p.bindType p.named[name]?

/-- Fresh results use the same nominal names as explicit local declarations.
    The file-wide default type leaves an inferred result unconstrained. -/
def PlaceTypes.hint? (p : PlaceTypes) (types : TypeNames) (name : String) :=
  (p.named? name).map types.annotation

/-- Keep a missing selector private while storing a signature for import. -/
def deferred (lookup : TypeLookup) : TypeLookup :=
  {lookup with name? := fun site n => lookup site n <|> TypeNames.variable? n}

/-- Lexical role declarations cannot take a type implicitly from a later consumer. -/
def sharedTypes (types : TypeNames) (route : TypeLookup) : TypeLookup :=
  {route with name? := fun site n => do
    let key ← route site n
    guard (key != n || Core.reservedTypeName n || types.bindings.contains n || (!Identifier.valid n true && !n.contains '.'))
    return key}

namespace Logical

/-- A whole signature introduces its parameters at the consuming
    procedure. The borrowed annotations keep their original binder sites. -/
def headerBinders (s : Cursor) (site : Site) (params : List String) :=
  if s.signatureTypes?.any (·.inherited) then params.map fun n => (n,site)
  else parameterSites s.tokens params

/-- An imported family can write its own signature. Its literal type
    tokens retain their original lookup before the worker shadows names. -/
def bindSignature? (s : Cursor) (p : PlaceTypes) : Option SignatureTypes := do
  let t ← s.signatureTypes?
  guard (!p.parameters.isEmpty)
  if t.inherited then
    return {t with lookup? := s.typeName?.map (TypeLookup.shadow (parameterSites s.tokens p.parameters))}
  let names := p.shadowing p.parameters
  let lookup? := p.lexical? <|> s.typeName?
  guard (!names.isEmpty || lookup?.isSome)
  return {t with names,lookup?}

@[inline] def annotationScope (s : Cursor) : Cursor × TypeBindings :=
  match s.signatureTypes? with
  | some t => if t.first ≤ s.pos && s.pos < t.stop then ({s with typeName? := t.lookup?},t.names) else (s,{})
  | none => (s,{})

def typeWord (stop : List String) (physical := false) : Parse String := do
  let start ← get
  -- Let expandNotation normalize type names and keep selectors in array counts.
  let raw ← typeOperand <| collectWord stop fun parts t =>
    if t.text.front == '`' && parts.contains "@" then symbolText t else t.text
  -- A whole physical slot marked vacant has no nominal type.
  if physical && (raw == "vacant" || raw == "`vacant`") then return "vacant"
  let scope := annotationScope start
  let ty := TypeNames.expandNotation (← typeSpelling (boundWord scope.1 (← get).pos raw))
  return TypeNames.instantiate scope.2 start.typeParams ty

end Logical
end Vive.Surface.Frame
