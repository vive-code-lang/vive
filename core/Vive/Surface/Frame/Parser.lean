-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Selectors
import Vive.Surface.Frame.Emit
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Logical.Exits
import Vive.Surface.Frame.Scalar
import Vive.Surface.Frame.TypePolicy

/-! Resolve names, types and call targets in the current scope.
    A reference to an outer place also records a lexical capture. -/
namespace Vive.Surface.Frame

def resolve (name : String) : Compile String := do
  let s ← get
  let n := s.path name
  if !s.observations.isEmpty && s.observations.contains n then
    problem (← peek) s!"use 'await {name}' to consume this task's observation"
  unless s.outer.isEmpty do captureUse ((n.splitOn ".").head!) .read
  return n

/-- Literal names in a statement fragment have no access to the
    caller's places. Explicit inputs retain their original scopes. -/
def State.missingInput? (s : State) (t : Token) : Option String := do
  guard (!privateName t.text && !(t.role matches .forwarded))
  let inputs ← s.fragment? t.toSite
  let root := t.text.takeWhile (· != '.')
  guard (s.cursor.hasPlace root && !s.workerInput inputs root)
  return s!"fragment needs an input for '{root}'. Pass a value or place to expand."

def resolveOperand (t : Token) : Compile String := do
  if let some why := (← get).missingInput? t then
    syntaxP <| Surface.parseError t "S_NAME" why
  resolve t.text

def declarationSite (d : Source.Line) : Compile String := do
  let path := d.file.getD (← get).cursor.path
  return s!"{path}:{d.number}:{d.column}"

def readOnlyReason? (name : String) (consume := false) : Compile (Option String) := do
  let l := (← get).logical
  let name := name.takeWhile (· != '.')
  unless l.readOnly.contains name do return none
  let change := if consume then s!"'take {name}' to consume it" else s!"'edit {name}' to update it"
  return some s!"'{name}' is read-only at {← declarationSite l.declaration}. Declare {change}. If the type permits copying, use 'val {name}' to work on a copy."

def writablePlace (n : Token) (action := "assignment") : Compile String := do
  let place ← resolveOperand n
  let s ← get
  unless s.cursor.hasPlace n.text || s.types.contains (place.takeWhile (· != '.')) do
    syntaxP <| Surface.parseError n "S_NAME" s!"unknown place '{n.text}'. Bind a new local with ':=' or declare it with 'let'."
  if let some why ← readOnlyReason? place then
    syntaxP <| Surface.parseError n "S_EFFECT" s!"{action} requires an edit parameter. {why}"
  unless s.outer.isEmpty do captureUse (place.takeWhile (· != '.')) .edit
  return place

/-- Packed reads and named results can supply a new lexical destination. -/
def outputPlace (n : Token) (ty : String) : Compile String := do
  if (← get).cursor.hasPlace n.text || n.text.contains '.' then writablePlace n
  else declare n ty

/-- Once a place is resolved, its physical root may be shadowed in the
    current scope. Only source names go through lexical lookup. -/
def placeType (name : String) : Compile (Option String) := do
  let st ← get
  return st.shapes.placeType? st.types name

def nameType (name : String) : Compile (Option String) := do
  let ty ← placeType (← resolve name)
  let st ← get
  return ty <|> st.shapes.indexedAliasType? st.cursor.fieldNames name

/-- A finite floating family is checked at both native precisions by Core. -/
def floatName? (ty : String) : Compile (Option String) := do
  return (← get).shapes.floatName? ty

def isFloatType (ty : String) : Compile Bool :=
  return (← floatName? ty).isSome

def isFixedInteger (ty : String) : Compile Bool := do
  return (← get).shapes.fixedInteger ty

private def rememberMiss (name : String) : Compile Unit :=
  modify fun st => {st with missingCalls := st.missingCalls.insert name}

def hasCall (name : String) : Compile Bool := do
  if (← get).calls.contains name then return true
  rememberMiss name
  return false

/-- A short procedure name resolves in the active namespace before the enclosing
    module. Preserve explicit type arguments and already qualified targets. -/
def callTarget (name : String) : Compile String := do
  let st ← get
  if st.localCalls.contains name then return name
  let (target,missing) := st.calls.resolveTarget st.logical.qualifier name
  if let some key := missing then rememberMiss key
  return target

/-- Template arguments use their original lexical scope after substitution.
    Literal applications use only the definition's bindings. -/
def Callables.definitionTarget? (s : Callables) (qualifier : String) (t : Token) : Except String (Option String) := do
  let some owner := s.owner? t.toSite | return none
  let some scope := s.scopeOf? owner | return none
  let name := Source.Targets.name t.text
  -- Members generated together belong to this instantiation. An unrelated
  -- declaration in the caller cannot supply a missing literal helper.
  let member := if name.startsWith qualifier then name else qualifier ++ name
  let member := (s.memberTarget? member).getD member
  if s.issued member owner then
    return some (s.nominals.call (member ++ t.text.drop name.length))
  let member? := (interfaceTarget? scope.protocols name).bind fun key => scope.procedures[key]?
  let target ← match scope.procedures[name]? <|> member? with
    | some key => pure (Source.Targets.bound key)
    | none =>
      if let some id := scope.nominals[name]? then pure id
      else if s.lexical name || s.nominals.bindings.contains name then throw s!"'{name}' is not in the template's defining scope"
      else pure name
  return some (s.nominals.call (target ++ t.text.drop name.length))

/-- Mark intrinsic names in the same lexical scope as ordinary calls.
    Literal extrema can inherit a width only when no declaration owns the name. -/
def CodeSymbols.valueNames? (members : CodeSymbols) (shapes : RecordShapes) (calls : Callables)
    (qualifier : String) (extrema : Bool) : Option ValueNames :=
  if (members matches .none) && !extrema then Option.none
  else some {
    find? := members.find?
    column? := members.column?
    intrinsic := fun t =>
      let n := t.text
      if extremum n then
        match calls.definitionTarget? qualifier t with
        | .error _ => false
        | .ok actual =>
          let target := actual.getD (calls.resolveTarget qualifier n).1
          extremum target && !calls.contains target
      else (n == "maskof" || n == "nameof") && !calls.contains n &&
        (shapes.lookup? (calls.nominals.resolve n)).isNone && (qualifier.isEmpty || !calls.lexical (qualifier ++ n)) }

def callAt (t : Token) : Compile String := do
  let st ← get
  match st.calls.definitionTarget? st.logical.qualifier t with
  | .ok none => callTarget t.text
  | .ok (some target) => pure target
  | .error e => problem t e

/-- Diagnose an inaccessible procedure when the caller actually needs one. -/
def requireVisibleCall (t : Token) : Compile Unit := do
  if let some reason := (← get).calls.privateReason? t.text then
    syntaxP <| Surface.parseError t "S_VISIBILITY" reason

/-- A missing procedure in an expression may still name a constructor. -/
def lookupCall (t : Token) (expression := false) : Compile (Option Callable) := do
  let st ← get
  let target := t.text
  match st.calls.lookup target with
  | .ok (some c) => return some c
  | .error reason => problem t reason
  | .ok none =>
    unless expression do requireVisibleCall t
    rememberMiss (Source.Targets.name target)
    return none

/-- Implicit destinations can reuse lexical places, but never a temporary
    whose physical name happens to match a formal or a field. -/
def visiblePlace? (key : String) : Compile (Option String) := do
  unless (← get).cursor.hasPlace key do return none
  return some (← resolve key)

def resolveArgument := mapArgument resolve

def resolveOperands (words : List String) : Compile (List String) :=
  let targets := Source.Targets.indices words
  words.zipIdx.mapM fun (w, i) =>
    if i == 0 || targets.contains i || Source.operandRole words i != .place then pure w else resolveArgument w

def State.operand (st : State) (stops : List String) : Parse String := do
  let t ← Surface.peek
  let word ← readOperand st.calls st.cursor (fun root => st.types.contains root || st.bindings.contains root) stops
  if let some why := st.missingInput? {t with text := word} then
    Surface.parseError t "S_NAME" why
  return word

def RecordShapes.scalarEndpoint? (shapes : RecordShapes) (calls : Callables)
    (name : String) (member : NumericMember) : Option ScalarEndpoint :=
  scalarMember? (shapes.scalar? ∘ calls.nominals.resolve) name member

def name : Compile Token := syntaxP parseName

def arguments : Compile (List String) := do
  syntaxP (parseOperands id ((← get).operand [",",")"]))

end Vive.Surface.Frame
