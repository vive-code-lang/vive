-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.Check.CallAccess
import Vive.Surface.Frame.OperandHints
import Vive.Surface.Frame.Scalar

/-! Infer argument and result types from declared places and the call context. -/
namespace Vive.Surface.Frame

partial def needsTypeArgument (params : List String) (ty : String) : Bool := Id.run do
  if params.isEmpty then return false
  let .ok (name,args) := Core.typeApplication ty | return false
  return params.contains name || args.any (needsTypeArgument params)

/-- A parameter from the enclosing call can constrain a produced value
    only when its type is known in the caller's scope. -/
def Callable.inputHint (c : Callable) (f : Source.Formal) : Option String :=
  if c.typeParams.isEmpty then f.type
  else f.type.filter fun ty => !needsTypeArgument c.typeParams (unanchored ty)

/-- A positional call reads named inputs once computed operands have
    finished. A wider slot can receive every value of the input type.
    Edits, transfers and both exits keep their original places. -/
@[inline] def Callable.widenInput {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (f : Source.Formal) (x : String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m String := do
  unless c.mode f == .read || c.mode f == .value do return x
  let some ty := c.inputHint f | return x
  let .wider domain := shapes.integerFit (← typeOf x) (some ty) | return x
  promote x ty domain

def Callable.widenInputs {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (args : List String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m (List String) := do
  let fs := c.frame.formals
  if fs.length != args.length || c.frame.entry.length != fs.length then return args
  (fs.zip args).mapM fun (f,x) => c.widenInput shapes f x typeOf promote

namespace Callable

/-- Supply a missing suffix after ordinary positional inputs. A complete
    call or a declaration with no defaults has nothing to expand. -/
def defaultInputs (c : Callable) (site : Site) (count : Nat) : List Expr := Id.run do
  let some defaults := c.frame.logical.bind (·.defaults?) | return []
  let missing := c.inputs.length - count
  return (defaultSuffix missing defaults).map fun (_,n) => defaultLiteral site n

/-- Read a delivered value in its own type before converting it. -/
inductive ResultConversion
  | integer (read : IntegerRead)
  | boolWord
  | requiresCast (actual : String)

/-- A taken input or a result retained on refusal keeps its declared place. -/
def singleFreshResult (c : Callable) : Bool := c.frame.logical.any fun exits =>
  match exits.success with
  | [n] => !exits.consumed.contains n && !exits.failure.contains n
  | _ => false

/-- Use the types of the resolved places. A type parameter can have the
    same spelling as an alias in the caller. -/
@[inline] def resultConversion? {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (resolve : String → Option Core.Ty) (typeOf : String → m (Option String))
    (src : String) (dst hint : Option String) :
    m (Option (String × ResultConversion)) := do
  if dst == some src || !c.singleFreshResult then return none
  let some target ← dst.elim (pure hint) typeOf | return none
  let some actual ← typeOf src | return none
  if actual == target then return none
  if shapes.boolean actual && shapes.isWord target then return some (target, .boolWord)
  unless shapes.isInteger target do return none
  let r := shapes.integerRead resolve (some actual) (some target)
  if r.implicit then return some (target, .integer r)
  -- A hint may come from an enclosing checked conversion.
  if dst.isSome && (r.fit matches .checked) && (r.referent?.isSome || shapes.isInteger actual) then
    return some (target, .requiresCast actual)
  return none

end Callable

/-- A cut, possibly followed by selections, computes a new receiver. -/
def clipped : Expr → Bool
  | .window .. => true
  | .field base _ => clipped base
  | _ => false

/-- A computed operand can initialize a fresh place. Borrow, edit and move
    expressions identify existing storage and retain their explicit modes. -/
def computedInput : Expr → Bool
  | .literal .. | .boolean .. | .binary .. | .index .. | .call .. => true
  | .name t => t.isDecimal
  | .unary op _ => !["move","edit","&"].contains op.text
  | .field root _ | .propagate _ root => computedInput root
  | _ => false

/-- A sibling or result can supply a concrete precision for an abstract
    formal. The value reader applies it only to contextual expressions. -/
def RecordShapes.inputType (shapes : RecordShapes) (e : Expr) (f : Source.Formal) (hint : Option String) : String :=
  let declared := f.type.getD "word"
  let target := hint.getD declared
  if target == declared || (shapes.floatPrecision? target).isSome then target
  else if (integerAtom e || (e matches .call {text := "if word", ..} _)) && shapes.fixedInteger target then target
  else declared

def Callable.needsContext (c : Callable) (shapes : RecordShapes) (f : Source.Formal) : Expr → Bool
  | .call .. | .unary {text := "..", ..} (.literal _ 0) => true
  | .propagate _ e => c.needsContext shapes f e
  | e =>
    let numeric := (decimalAtom? e).isSome || (e matches .binary .. | .unary {text := "-", ..} _)
    integerAtom e || (computedInput e && c.mode f == .take) ||
      (numeric && (c.inputHint f).all fun ty => (shapes.floatPrecision? ty).isSome)

namespace Callables

def inferStorage (s : Callables) (c : Callable) (evidence : Array (Source.Formal × String)) :
    Except String Callable := do
  let matched ← c.inferStorage evidence s.associated (unresolved := s.aliasScope)
  if matched.typeParams.isEmpty then return matched
  let some scope := s.aliasScope | return matched
  c.inferStorage evidence s.associated (← scope.get) s.parameters

def inferExpression (s : Callables) (c : Callable) (evidence : Array (Source.Formal × String))
    (expected : Option String) : Except String Callable := do
  -- A nested call has no destination yet. Supply the consuming parameter's
  -- type as the last piece of evidence without creating a temporary.
  let mut evidence := evidence
  if let some ty := expected then
    if let [f] := c.successResults then evidence := evidence.push (f,ty)
  let resolved ← s.inferStorage c evidence
  unless resolved.typeParams.isEmpty do
    for f in resolved.frame.formals do
      let ty := (f.type <|> resolved.frame.resultType f.name).getD "word"
      if !f.live && needsTypeArgument resolved.typeParams (unanchored ty) then
        throw s!"cannot infer the type of '{f.name}'. Declare the result type or supply type arguments"
  return resolved

/-- Only equal storage can receive a result without conversion. Compare
    anchored types by their full spelling to retain the borrow origin. -/
def inlineResult (s : Callables) (ty dst : String) : Bool :=
  ty == dst || (!ty.contains '@' && !dst.contains '@' &&
    (s.storageType? ty).any fun t => s.storageType? dst == some t)

/-- Repeated destinations need ordered publication. Index vacancies once
    for a tuple, as its bindings may be introduced on either side of the
    argument evaluation. -/
def freshResults (targets before after : List String) : Analysis.NameIndex Bool :=
  if targets matches [] | [_] then ⟨fun n => before.contains n || after.contains n⟩
  else if Vive.allDistinct targets then ⟨(Std.HashSet.ofList (before ++ after)).contains⟩
  else ⟨fun _ => false⟩

structure ResultPlace where
  ty : String
  direct : Bool

/-- A loan needs its own slot when the caller receives the integer it
    refers to. A reference destination receives the grant directly. -/
def ResultPlace.directTo (p : ResultPlace) (c : Callable) (shapes : RecordShapes) (dst : Option String) :=
  p.direct && !(dst.any (fun ty => ty != p.ty && shapes.isInteger ty) && c.singleFreshResult)

/-- A loan is installed directly by a call edge. Its local has no formal
    origin. A scoped product instead keeps its anchors in the caller's names. -/
def resultPlace (s : Callables) (ty : String) (actual : String → String := id) : ResultPlace :=
  if !ty.contains '@' then ⟨ty, (Core.TypeExpr.builtinAtom ty <|> s.storageType? ty).any Core.Ty.isLoanResult⟩
  else if (s.storageType? ty).any Core.Ty.isLoan then ⟨unanchored ty, true⟩
  else ⟨reanchor ty actual, false⟩

end Callables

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
    Numeric literals can take their type from a later operand. -/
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
