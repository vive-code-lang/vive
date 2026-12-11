-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.Check.CallAccess
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric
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

/-- A delivered scalar can widen automatically. With a concrete
    destination, narrowing needs a checked conversion in the source. -/
inductive ResultConversion
  | integer (domain : Core.IntDomain)
  | boolWord
  | requiresCast (actual : String)

/-- Use the types of the resolved places. A type parameter can have the
    same spelling as an alias in the caller. A taken input or an output
    returned on refusal keeps its declared place on both exits. -/
@[inline] def resultConversion? {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (typeOf : String → m (Option String)) (src : String) (dst hint : Option String) :
    m (Option (String × ResultConversion)) := do
  if dst == some src then return none
  let some exits := c.frame.logical | return none
  let [n] := exits.success | return none
  if exits.consumed.contains n || exits.failure.contains n then return none
  let some target ← dst.elim (pure hint) typeOf | return none
  let some actual ← typeOf src | return none
  if actual == target then return none
  if shapes.boolean actual && shapes.isWord target then return some (target, .boolWord)
  match shapes.integerFit (some actual) (some target) with
  | .identity => return none
  | .wider domain => return some (target, .integer domain)
  | .checked =>
    -- A hint may come from an enclosing checked conversion.
    if dst.isSome && shapes.isInteger actual && shapes.isInteger target then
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

/-- Only a source literal itself receives the precision of a float context.
    Arithmetic on integer operands stays in its original domain. -/
def decimalAtom? : Expr → Option Token
  | .name t | .literal t _
  | .unary { text := "-", .. } (.name t) | .unary { text := "-", .. } (.literal t _) =>
    if t.isBase10 then some t else none
  | _ => none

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

/-- A sibling place or destination can fix the type of a nested producer.
    Match once for the call. Final admission still uses the evaluated inputs. -/
def nestedHints (s : Callables) (c : Callable) (args : List Expr)
    (shapes : RecordShapes) (lookup : String → Option String)
    (results : List (Option String)) : Std.HashMap String String := Id.run do
  let inputs := c.inputs.zip args
  unless inputs.any (fun (f,e) => (c.inputHint f).isNone && c.needsContext shapes f e) do return {}
  let mut known := #[]
  for (f,e) in inputs do
    if let some ty := shapes.placeEvidence lookup e then known := known.push (f,ty)
  for (f,ty?) in c.successResults.zip results do
    if let some ty := ty? then known := known.push (f,ty)
  if known.isEmpty then return {}
  let .ok instance_ := s.inferStorage c known | return {}
  let mut hints := {}
  for (f,e) in instance_.inputs.zip args do
    if instance_.needsContext shapes f e then
      if let some ty := instance_.inputHint f then hints := hints.insert f.name ty
  return hints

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

/-- A loan is installed directly by a call edge. Its local has no formal
    origin. A scoped product instead keeps its anchors in the caller's names. -/
def resultPlace (s : Callables) (ty : String) (actual : String → String := id) : ResultPlace :=
  if !ty.contains '@' then ⟨ty, (Core.TypeExpr.builtinAtom ty <|> s.storageType? ty).any Core.Ty.isLoanResult⟩
  else if (s.storageType? ty).any Core.Ty.isLoan then ⟨unanchored ty, true⟩
  else ⟨reanchor ty actual, false⟩

end Callables

end Vive.Surface.Frame
