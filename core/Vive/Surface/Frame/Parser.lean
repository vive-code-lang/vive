-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Selectors
import Vive.Surface.Frame.Emit
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Logical.Exits
import Vive.Surface.Frame.TypePolicy

/-! Resolve names, types and call targets in the current scope.
    A reference to an outer place also records a lexical capture. -/
namespace Vive.Surface.Frame

def resolve (name : String) : Compile String := do
  let s ← get
  let n := s.path name
  unless s.outer.isEmpty do captureUse ((n.splitOn ".").head!) .read
  return n

def declarationSite (d : Source.Line) : Compile String := do
  let path := d.file.getD (← get).cursor.path
  return s!"{path}:{d.number}:{d.column}"

def readOnlyReason? (name : String) (consume := false) : Compile (Option String) := do
  let some l := (← get).logical | return none
  unless l.readOnly.contains name do return none
  let change := if consume then s!"'take {name}' to consume it" else s!"'edit {name}' to update it"
  return some s!"'{name}' is read-only at {← declarationSite l.declaration}. Declare {change} or 'val {name}' to work on a copy."

def writablePlace (n : Token) (action := "assignment") : Compile String := do
  let place ← resolve n.text
  if let some why ← readOnlyReason? place then
    syntaxP <| Surface.parseError n "S_EFFECT" s!"{action} requires an edit parameter. {why}"
  unless (← get).outer.isEmpty do captureUse place .edit
  return place

/-- An implicit assignment names one place throughout the procedure. A lexical
    binding shadows that place. Core checks its occupancy at every join. -/
def bindLocal (n : Token) (ty : String) : Compile String := do
  let dst ← writablePlace n
  if n.text.contains '.' || (← get).cursor.hasPlace n.text then return dst
  implicitLocal n dst ty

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
  if (← get).logical.bind (·.floatParam) == some ty then return some ty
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
  let name := st.calls.nominals.call name
  if let some target := st.calls.localTarget? name then return target
  if let some member := st.calls.memberTarget? name then return member
  let qualifier := (st.logical.map (·.qualifier)).getD ""
  if !qualifier.isEmpty then
    let stem := Source.Targets.name name
    if !stem.startsWith qualifier then
      let qualified := qualifier ++ stem
      if st.calls.lexical qualified then return qualifier ++ name
      rememberMiss qualified
  if st.calls.localTargets.prefixes.isEmpty then return name
  let (target,missing) ← liftM <| st.calls.prefixTarget st.shapes st.signature name
  missing.forM rememberMiss
  if target != name then
    modify fun s => {s with missingTypes := s.missingTypes.insert (Source.Targets.name name)}
  return target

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
    rememberMiss ((target.splitOn "<").head!)
    return none

/-- Implicit destinations can reuse lexical places, but never a temporary
    whose physical name happens to match a formal or a field. -/
def visiblePlace? (key : String) : Compile (Option String) := do
  unless (← get).cursor.hasPlace key do return none
  return some (← resolve key)

def resolveArgument := mapArgument resolve

def resolveOperands (words : List String) : Compile (List String) :=
  let targets := Source.Targets.indices words
  let op := words.headD ""
  words.zipIdx.mapM fun (w, i) =>
    if i == 0 || targets.contains i || Source.selector op i then pure w else resolveArgument w

def State.operand (st : State) :=
  readOperand st.cursor fun root => st.types.contains root || st.bindings.contains root

def RecordShapes.scalarEndpoint? (shapes : RecordShapes) (calls : Callables) :=
  scalarMember? fun ty =>
    if calls.parameters.contains ty then none else shapes.scalar? (calls.nominals.resolve ty)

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

def wordsUntil (stops : List String) : Compile String := syntaxP <| parseWord stops

def name : Compile Token := syntaxP parseName

def arguments : Compile (List String) := do
  syntaxP (parseOperands id ((← get).operand [",",")"]))

end Vive.Surface.Frame
