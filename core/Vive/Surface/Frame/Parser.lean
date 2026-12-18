-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Selectors
import Vive.Surface.Frame.Emit
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Logical.Exits
import Vive.Surface.Frame.Scalar
import Vive.Surface.Frame.TypePolicy

/-! Resolve names, types and call targets in the current scope.
    A reference to an outer place also records a lexical capture. -/
namespace Vive.Surface.Frame

/-- A written place must be in scope where it is read. Lowered
    operands can also carry literals and generic bounds. -/
def State.available (s : State) (name place : String) : Bool :=
  if s.cursor.hasPlace name || s.types.contains place then true
  else
    let root := place.takeWhile (· != '.')
    !(Identifier.valid root true || privateName root) || (root != place &&
      (s.cursor.hasPlace root || s.types.contains root ||
       (s.calls.parameters.contains root && (place == root ++ ".min" || place == root ++ ".max"))))

def unknownPlace (t : Token) : Compile α := do
  if let some (family,field) := Identifier.qualified t.operandName.text then
    if (field == "len" || field == "stride") && ((← get).codes.groupAt? {t with text := family}).isSome then
      syntaxP <| Surface.parseError t "S_NAME" s!"count the codes with '{family}::*.len'"
  let group := (← get).logical.inputGroups.widths.contains t.text
  let hint := if t.text == "_" then "Name a discarded value to read it."
    else "Bind a new local with ':=' or declare it with 'let'."
  let why := if group then s!"select or forward an input of '{t.text}'"
    else s!"unknown place '{t.operandName.text}'. {hint}"
  syntaxP <| Surface.parseError t (if group then "S_SIGNATURE" else "S_NAME") why

private def State.lastOperand (s : State) (name : String) (fallback : Token) : Token :=
  let root := name.takeWhile (· != '.')
  let t := (s.cursor.tokens[:s.cursor.pos].findRev? (·.unquoted.text == root)).getD fallback
  {t with text := name}

/-- A type probe may name a fresh destination or a method's type.
    An ordinary operand must be available at this point in the body. -/
@[inline] def readName (required : Bool) (source? : Option Token) (name : String) : Compile String := do
  let s ← get
  let place := s.path name
  if required && !s.available name place then
    return ← unknownPlace (source?.getD (s.lastOperand name (← peek)))
  if !s.observations.isEmpty && s.observations.contains place then
    return ← problem (source?.getD (s.lastOperand name (← peek))) s!"use 'await {spellName name}' to consume this task's observation"
  unless s.outer.isEmpty do captureUse (Text.before place '.') .read
  return place

def probe := readName false none
def resolve := readName true none

def resolveOperand (t : Token) (required := true) : Compile String := do
  let s ← get
  if let some why := s.missingInput? t then
    syntaxP <| Surface.parseError t "S_NAME" why
  readName required (some t) t.text

/-- Allocate a Core label at the first definition or jump. Place
    aliases have their own namespace and scope. -/
def controlLabel (t : Token) : Compile Token := do
  let s ← get
  if privateName t.text then
    if let some key := s.privateLabels[t.text]? then return {t with text := key}
    let key ← freshLabel
    modify fun st => {st with privateLabels := st.privateLabels.insert t.text key}
    return {t with text := key}
  if (s.calls.fragment? t.toSite).isSome then
    syntaxP <| Surface.parseError t "S_NAME" s!"pass the caller label '{t.text}' as a syntax input"
  return t

def readLabel : Compile Token := do controlLabel (← syntaxP parseName)

def declarationSite (d : Source.Line) : Compile String := do
  let path := d.file.getD (← get).cursor.path
  return s!"{path}:{d.number}:{d.column}"

private def State.slotNames (s : State) (slot : String) :=
  let path := (s.signature.logical.bind (·.inputPaths?)).bind (·.lookup slot)
  let labels := path.getD [(s.slotLabels.lookup slot).getD slot]
  labels.map (Surface.spellName ∘ SourceSlots.operandLabel)

private def State.expandedOperand? (s : State) (site : Site) : Option String := do
  let row ← s.calls.bodySites[site.line-1]?
  let .bound name _ _ := row.token site.sourceColumn | none
  return name

/-- A template input can supply a single key or an entire path.
    A conversion hint names the input where it was written. -/
def State.writtenOperand? (s : State) (e : Expr) : Option String := do
  let key? := s.expandedOperand? e.site
  match e with
  | .name t =>
      if let some key := key? then return key
      guard (s.reserved.contains t.text)
      return ".".intercalate (s.slotNames t.tagName)
  | .literal _ n => return key?.getD (toString n)
  | .field base f =>
      if let some key := key? then
        if s.expandedOperand? base.site == some key then return key
      return (← s.writtenOperand? base) ++ "." ++ key?.getD (spellName f.tagName)
  | .index base _ i =>
      if let some key := key? then return key
      return (← s.writtenOperand? base) ++ "[" ++ (← s.writtenOperand? i) ++ "]"
  | _ => none

def readOnlyReason? (name : String) (consume := false) : Compile (Option String) := do
  let s ← get
  let l := s.logical
  let slot := name.takeWhile (· != '.')
  unless l.readOnly.contains slot do return none
  let names := s.slotNames slot
  let name := names.getLast?.getD slot
  let display := ".".intercalate names
  let row := s.calls.bodySites[l.declaration.number-1]?
  let origin := locateLine row l.declaration
  let change := if consume then s!"'take {name}' to consume it" else s!"'edit {name}' to update it"
  return some s!"'{display}' is read-only at {← declarationSite origin}. Declare {change}. If the type permits copying, use 'val {name}' to work on a copy."

def writablePlace (n : Token) (action := "assignment") : Compile String := do
  let place ← resolveOperand n false
  let s ← get
  unless s.cursor.hasPlace n.text || s.types.contains (place.takeWhile (· != '.')) do
    unknownPlace n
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

@[inline] private def nameTypeAt (source? : Option Token) (name : String) : Compile (Option String) := do
  let ty ← placeType (← readName false source? name)
  let st ← get
  return ty <|> st.shapes.indexedAliasType? st.cursor.fieldNames name

def nameType := nameTypeAt none
def operandType (t : Token) := nameTypeAt (some t) t.text

/-- Resolve either a concrete precision or a floating parameter. -/
def floatName? (ty : String) : Compile (Option String) := do
  return (← get).shapes.floatName? ty

def isFloatType (ty : String) : Compile Bool :=
  return (← floatName? ty).isSome

def isFixedInteger (ty : String) : Compile Bool := do
  return (← get).shapes.fixedInteger ty

private def rememberMiss (name : String) : Compile Unit :=
  modify fun st => {st with missingCalls := name :: st.missingCalls}

def hasCall (name : String) : Compile Bool := do
  if (← get).calls.contains name then return true
  rememberMiss name
  return false

private def trackTarget (site? : Option Token) : Except String (String × Option String) → Compile String
  | .error reason => do problem (site?.getD (← peek)) reason
  | .ok (target,missing) => do
    if let some key := missing then rememberMiss key
    return target

def callTarget (name : String) : Compile String := do
  let st ← get
  trackTarget none (st.calls.resolveTarget st.logical.qualifier name (declaresLocal st.localCalls name))

/-- Bind numeric parameters, template constructors and receivers in their defining scope. -/
def Callables.valueNames? (calls : Callables) (shapes : RecordShapes)
    (qualifier : String) (localWorker : String → Bool := fun _ => false) : Option ValueNames :=
  if calls.parameters.isEmpty && calls.definitions.isEmpty && calls.instances.get.isEmpty then Option.none
  else some {
    operation? := fun t => do
      guard (!t.isIntrinsic && !t.isConstructor)
      if shapes.scalarParam t.text then
        let decl? := do
          let p ← shapes.procedure?
          (← calls.own[p.name]?).binders.lookup t.text
        if decl?.all (sameScope calls.bodySites · t.toSite) then
          return {t with role := .constructor}
      let owner ← calls.owner? t.toSite
      let scope ← calls.scopeOf? owner
      let authored := t.operandName.text
      guard (authored == t.text || !localWorker t.text)
      let name := Source.Targets.name authored
      let constructor := scope.nominals.contains name || (owner.inputs?.isSome && authored == t.text &&
        (qualifiedMember? name).any fun (root,tag,_) =>
          (scope.nominals[root]?.bind shapes.lookup?).any fun shape => (shape.case? tag).isSome)
      let receiver := name.contains '.' && Id.run do
        let root := name.takeWhile (· != '.')
        return !scope.imports.contains root && calls.fileScope.any (·.imports.contains root)
      guard (constructor || receiver)
      guard (← (calls.definitionProcedure? qualifier name owner scope (localWorker name)).toOption).isNone
      let role : TokenRole := if !constructor then .receiver t.selectorSite else
        match t.role with | .declared key _ => .declared key true | _ => .constructor
      return {t with text := if constructor then authored else t.text, role} }

def callAt (t : Token) : Compile String := do
  let st ← get
  trackTarget (some t) (st.calls.targetAt st.logical.qualifier t (declaresLocal st.localCalls t.text))

/-- Carry the written call name through qualification and specialization. -/
def targetToken (t : Token) (target : String) : Token :=
  if t.text == target then t else
    let role := match t.role with
      | .ordinary | .qualified .. => TokenRole.spelling t.text
      | .composed _ => .spelling ((t.privateSpelling? t.text).getD t.text)
      | other => other
    {t with text := target, role}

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

def resolveArgument (word : String) : Compile String :=
  -- The layout reader resolves a group as a unit. Its marker is not a local place.
  if word == "_" || Source.hasMarker word '%' then pure word else mapArgument resolve word

def resolveOperands (words : List String) : Compile (List String) :=
  let targets := Source.Targets.indices words
  words.zipIdx.mapM fun (w, i) =>
    if i == 0 || targets.contains i || Source.operandRole words i != .place then pure w else resolveArgument w

def State.operandText (st : State) :=
  readOperand st.calls st.cursor (fun root => st.types.contains root || st.bindings.contains root)

def State.operand (st : State) (stops : List String) : Parse String := do
  let t ← Surface.peek
  let word ← st.operandText stops
  if let some why := st.missingInput? {t with text := word} then
    Surface.parseError t "S_NAME" why
  return word

def RecordShapes.scalarEndpoint? (shapes : RecordShapes) (calls : Callables)
    (origin? : Option Token) (name : String) (member : NumericMember) : Option ScalarEndpoint := do
  if member matches .extent then
    let origin ← origin?
    let .ok (some layout) := calls.byteLayoutAt? origin.toSite name true | none
    return .encoding layout.extent.toNat
  scalarMember? shapes.scalar? name member fun ty => do
    let some origin := origin? | return calls.nominals.annotation ty
    calls.appliedAt? origin ty

/-- Set members are closed expressions in the current lexical environment. -/
def Callables.memberScope (calls : Callables) (shapes : RecordShapes) (local_ : String → Bool)
    (wrapping : Bool) : StaticWord.Scope :=
  let callable := fun n => local_ n || calls.contains n
  let parameter? := fun site n => if calls.parameters.contains n then calls.typeAt? site n else none
  {shapes, wrapping, aliases := calls.aliasScope, lexical? := some (StaticWord.resolve calls.nominals calls.scopeAt? callable parameter?)}

def name : Compile Token := syntaxP parseName

end Vive.Surface.Frame
