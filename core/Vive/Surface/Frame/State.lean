-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.TypeNet
import Vive.Surface.Frame.Closure.Edit
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Frame.Observations
import Vive.Surface.Frame.Owners
import Vive.Surface.Frame.Tables

/-! Lexical bindings and context for a framed body. Reading a token
    advances only the cursor in the current compilation state. -/
namespace Vive.Surface.Frame

/-- Each backing owner has a storage type and a slot, in acquisition order. -/
abbrev OwnerSlots := List (String × String)

def unevenOwners : String :=
  "Borrowing arms must keep the same fresh owner types in the same order. Bind the owners before the choice."

inductive YieldTarget where
  | jump (label : String)
  | exit (ok : Bool)

structure YieldJoin where
  widths : Array (Option String) := #[]
  peers : List (Array (Option String)) := []
  literals : List (Nat × Token × Nat) := []
  target : YieldTarget
  homes : List (String × OwnerSlots) := []
  yields : Nat := 0
  retained : List String := []
  /-- Earlier scalar arms share one promotion at the original join.
      Arms using the final width jump past it to the final label. -/
  promotion? : Option (Core.IntDomain × String × String) := none

/-- A yield closes the innermost match value or resident edit. -/
inductive BlockValue where
  | resident
  | exit (ok : Bool)
  | slots (names : Array Token) (places : Array (Option String)) (join : YieldJoin) (keep : Nat)
      (inferred : Bool)

def BlockValue.join? : BlockValue → Option YieldJoin
  | .slots _ _ join .. => some join
  | _ => none

def BlockValue.lenders? (b : Option BlockValue) (dst : String) :=
  b.bind fun block => block.join?.bind (·.homes.lookup dst)

def BlockValue.yielded (destinations : Array String) : BlockValue → BlockValue
  | .slots names places join keep inferred => Id.run do
    let mut homes := join.homes
    unless homes.isEmpty do
      for n in names, dst in destinations do
        if n.text == "_" then homes := homes.filter (·.1 != dst)
    let places := if inferred then destinations.map some else places
    return .slots names places {join with homes, yields := join.yields+1} keep inferred
  | b => b

def BlockValue.owners (result : Option BlockValue) : Except String (List String) := do
  let some join := result.bind (·.join?) | return []
  let mut owners := []
  for (_,homes) in join.homes do
    for (_,slot) in homes do
      unless join.retained.count slot == join.yields do throw unevenOwners
      owners := slot :: owners
  return owners.reverse

/-- Only the temporary owners lent to the result survive the call. -/
def BlockValue.lent (dst : String) (since : Nat) (steps : List Close) (types : Std.HashMap String String) :
    BlockValue → BlockValue
  | .slots names ps join keep inferred => Id.run do
    let mut homes := []
    for step in steps do
      if step.id ≤ since then break
      if let ["drop",slot] := step.words then
        if step.onSuccess then homes := (types[slot]!,slot) :: homes
    let join := if homes.isEmpty then join else {join with homes := join.homes ++ [(dst,homes)]}
    return .slots names ps join keep inferred
  | b => b

def BlockValue.held (owner : String) : BlockValue → BlockValue
  | .slots names ps join keep inferred =>
    .slots names ps {join with retained := owner :: join.retained} keep inferred
  | b => b

/-- Retain only the owners lent to a joined result. -/
def YieldJoin.close [Monad m] (join : YieldJoin) (keep : Nat) (steps : List Close)
    (settle : Close → m Unit) (hold : String → m Unit) : m Unit := do
  for step in steps do
    if step.id == keep then break
    unless step.onSuccess do continue
    if let ["drop",slot] := step.words then
      if join.homes.any (fun row => row.2.any (·.2 == slot)) then
        hold slot
        continue
    settle step

structure Recovery where
  label : String
  keep : Nat
  deriving BEq, Hashable

/-- A lexical closure fixes the actual captured places at its declaration,
    even when later scopes shadow their names. -/
structure LocalCall where
  target : String
  actuals : List (String × CallMode)
  frame : Source.Signature
  deriving Inhabited

/-- Preserve a nested body's original command positions before any
    match guards or declarations are inserted. Only proof queries retain it. -/
structure ObservedBody where
  locals : Array String
  lines : Array Source.Line
  matchGuards : Std.HashMap Nat (Array Source.Line)
  expressions : Observed
  tasks : List Source.TaskObservation

structure ObservedFrame extends Observed where
  workers : Std.HashMap String ObservedBody := {}

/-- The kind determines how a generated worker is found in its lexical
    parent. All resident edits, including packed writes, are exchanges. -/
inductive WorkerKind where
  | closure | ambient | exchange | task
  deriving BEq, Hashable

def WorkerKind.label : WorkerKind → String
  | .closure => "closure"
  | .ambient => "ambient"
  | .exchange => "exchange"
  | .task => "task"

def editorKey (row : String) (fields : List (List String)) (packed : Option String) : String :=
  let key := "_".intercalate ((row :: fields.map (".".intercalate ·)).map Identifier.component)
  packed.elim key fun fmt => "octets_" ++ fmt ++ "_" ++ key

structure WorkerName where
  stem : String
  declaration : String
  target : String

abbrev WorkerNames := Std.HashMap (WorkerKind × String) WorkerName

/-- Joined results are ordinary places. An independent empty, non-forgettable
    product records the obligation to observe them along every ordinary path. -/
abbrev Observation := Source.TaskObservation

abbrev ImportedPlaces := Std.HashMap String (FrameSyntax.Frame × String)

structure State.Procedure where
  procedure : String := ""
  shapes : RecordShapes := {}
  tables : Tables := {}
  logical : LogicalExits
  placeTypes : PlaceTypes := {}
  signature : Source.Signature
  file : Option String
  codes : Codes := {}
  /-- Preserve the supplier and member even through a renamed lexical capture. -/
  importedPlaces : ImportedPlaces := {}

/-- A handler is lowered in its lexical scope. Its row indices stay
    relative until the procedure appends it after the ordinary exits. -/
structure RefusalBody where
  lines : Array Source.Line := #[]
  guards : Std.HashMap Nat (Array Source.Line) := {}
  spans : OperandSpans := {}

structure State.Control where
  handlers : Array RefusalBody := #[]
  lastClose : Nat := 0
  loop : Option (String × String × Nat) := none
  failureLabel : String := ""
  retry : Option Recovery := none
  cleanups : Std.HashMap (Nat × Recovery) String := {}
  cleanupBodies : Array (Array (String × Close) × String) := #[]
  faults : Array (Site × String × List Close) := #[]
  labelDuties : List (String × Source.LabelDuties) := []
  privateLabels : Std.HashMap String String := {}
  labelPlaces : List (String × List (String × String)) := []
  pastLabel : Bool := false
  blockValue? : Option BlockValue := none
  matchGuards : Std.HashMap Nat (Array Source.Line) := {}

/-- Detached slot to source line and whether the opening consumes it. -/
abbrev Openings := Std.HashMap String (Nat × Bool)

/-- Restored together on leaving a lexical block. -/
structure State.Scope where
  bindings : Std.HashMap String String := {}
  /-- The physical children of an opening belong to its lexical arm,
      including during deferred inference and delivery. -/
  projections : Std.HashMap String String := {}
  scope : Std.HashSet String := {}
  scopeNames : List Source.ScopedPlace := []
  nested : Bool := false
  closing : List Close := []
  openings : Openings := {}
  recoveryLabel : Option Recovery := none
  calls : Callables := {}
  localCalls : Std.HashMap String LocalCall := {}
  /-- Projected types and written arguments within this statement's lexical scope. -/
  producers : Std.DHashMap (Nat × Nat × ProducerQuery) (fun k => Expr × k.2.2.Answer) := {}

/-- During capture discovery, nested workers postpone reading through
    their receivers. Only the final pass needs their projected bodies. -/
inductive CapturePass where
  | body
  | uses
  | deferred
  deriving BEq

def CapturePass.child (pass : CapturePass) (shared : Bool) : CapturePass :=
  if shared || pass != .body then .uses else .body

structure State.Workers where
  editor? : Option EditTarget := none
  capturePass : CapturePass := .body
  captures : Std.HashMap String CallMode := {}
  outer : Std.HashSet String := {}
  generated : WorkerNames := {}
  helpers : Array Source.Declaration := #[]
  observations : Std.HashMap String Observation := {}
  observed : Option ObservedFrame := none

abbrev OwnerInput := Site × String

structure OwnerGrant where
  slot : String
  alias? : Option String

/-- Each fresh owner has one slot shared by the inputs in alternative arms. -/
structure ChoiceLenders where
  result : String
  slots : List (OwnerInput × OwnerGrant)
  nested : List Site

def ChoiceLenders.receives (p : ChoiceLenders) (dst : String) :=
  p.result == dst || p.slots.any (·.2.slot == dst)

/-- An operand retains its pending lenders. At a choice, the arm
    carries only the drops for slots reserved across the join. -/
def stagedLenders (steps : List Close) (since : Nat) (arm : Bool) (plan : Option ChoiceLenders) :=
  let pending := (steps.takeWhile (·.id > since)).filter (·.onSuccess)
  if !arm then (pending,[]) else pending.partition fun step =>
    match step.words with
    | ["drop",slot] => plan.any (·.receives slot)
    | _ => false

structure UnwindOrder where
  seen : Nat := 0
  /-- Potential owners in descending physical order. -/
  owners : List String := []
  /-- A matching lexical cleanup and the fresh outputs above it. -/
  matched? : Option (Nat × List String) := none

/-- A continuation for an operand whose type still needs a later peer. -/
structure Delayed (α : Type) where
  edge : String
  site : Site
  operands : Array Expr
  pastLabel : Bool
  scope : α

structure YieldScope where
  names : State.Scope
  cursor : Cursor
  ambient : Bool
  loop : Option (String × String × Nat)
  retry : Option Recovery

structure State.Storage where
  delayed : List (Delayed YieldScope) := []
  wordTemps : Array String := #[]
  reserved : Std.HashSet String := {}
  scopedPlaces : List Source.ScopedPlace := []
  /-- Labels for fresh storage. Arm-specific names of an existing place stay lexical. -/
  slotLabels : List (String × String) := []
  choiceLenders? : Option ChoiceLenders := none
  discardedWord? : Option String := none
  unwindOrder : UnwindOrder := {}

/-- Keep frequently updated fields together. Advancing the cursor or emitting a
    line leaves the nested records intact. -/
structure State extends State.Procedure, State.Control, State.Scope, State.Workers, State.Storage where
  cursor : Cursor
  serial : Nat := 0
  lines : Array Source.Line := #[]
  newlyDeclared : List String := (signature.formals.filter (!·.live)).map (·.name)
  /-- Physical slot names and their Core declarations, in allocation order. -/
  localSlots : Array (String × String) := #[]
  types : Std.HashMap String String := {}

def State.locals (s : State) :=
  let slots := s.localSlots.map Prod.snd
  s.discardedWord?.elim slots fun name => slots.push (name ++ ":word")

def State.observedBody (s : State) (o : ObservedFrame) : ObservedBody :=
  ⟨s.locals,s.lines,s.matchGuards,o.toObserved,s.observations.values⟩

abbrev Compile := Pass State



/-- Prefix shared by worker generation and lookup of its lexical parent. -/
def workerPrefix (kind : WorkerKind) (base : String) :=
  "_" ++ kind.label ++ "_" ++ Identifier.workerComponent base ++ "_"

/-- Lift a worker in its caller's type scope. The declaration retains the
    bounds on parameters and the call supplies just their names. -/
def workerName (calls : Callables) (procedure : String) (kind : WorkerKind) (suffix : String)
    (moduleKey? : Option String) : WorkerName := Id.run do
  let name := Source.Targets.name procedure
  let shared? := if kind == .ambient then some suffix
    else if calls.parameters.isEmpty then moduleKey? else none
  let stem := calls.freshWorker <| match shared? with
    | some key => "_" ++ kind.label ++ "_module_" ++ key
    | none => workerPrefix kind name ++ suffix
  let args := calls.parameters
  let target := if args.isEmpty then stem else stem ++ "<" ++ String.intercalate "," args ++ ">"
  return ⟨stem, Source.Targets.withName procedure name stem, target⟩

@[inline] def State.workerName (s : State) (kind : WorkerKind) (suffix : String) (moduleKey? : Option String := none) :=
  Frame.workerName s.calls s.procedure kind suffix moduleKey?

@[inline] def syntaxP (p : Parse α) : Compile α := fun st =>
  match p st.cursor with
  | .ok a c => .ok a {st with cursor := c}
  | .error e _ => .error e st

@[inline] def peekAt (n : Nat) : Compile Token := fun s => .ok (s.cursor.tokenAt (s.cursor.pos+n)) s
@[inline] def peek : Compile Token := fun s => .ok s.cursor.tokenAt s
@[inline] def take := syntaxP Surface.take
@[inline] def expect (s : String) := syntaxP (Surface.expectKeyword s)
@[inline] def accept (s : String) := syntaxP (Surface.acceptKeyword s)
def problem (t : Token) (msg : String) : Compile α := syntaxP (Surface.syntaxError t msg)

/-- A copy or loan has no frame identity of its own. Check an imported
    member before replacing it with a generated slot. Core checks the rest. -/
def checkImportedPlace (site : Unit → Site) (target : String) (callee : Callable)
    (formal place : String) : Compile Unit := do
  let s ← get
  let some (frame,member) := s.importedPlaces[place]? | return
  let site := site ()
  let visible := (Source.preferredNames s.calls.nominals.bindings).getD frame.key frame.name
  let field := s!"'{visible}.{Surface.spellName member}'"
  let hint := s!"{field} is an imported frame member. Copy its value to a local first, then pass the local."
  let role := (callee.frame.logical.bind (·.inputPaths?)).bind (·.lookup formal)
  let label := role.elim (SourceSlots.operandLabel formal) (".".intercalate ·)
  let reason := Core.IR.FrameOrigin.mismatch target label callee.origin.location hint
  let reason := match s.calls.frameOrigins[frame.key]? with
    | some row => reason ++ Core.IR.FrameOrigin.note row.location s!"Frame '{frame.name}' is declared here."
    | none => reason ++ s!" The frame is supplied by '{frame.origin}'."
  throw (LocatedMessage.render (some s.cursor.path) site.sourceLine (.token site.sourceColumn) reason)

def State.isScalar (st : State) (ty : String) : Bool :=
  st.shapes.isScalar ty

def State.singleVisit (st : State) : Bool :=
  !st.pastLabel && st.loop.isNone && st.retry.isNone

/-- The non-source name fixes the physical root across lexical shadows.
    Both paths vanish before Core, including the short name used by frame calls. -/
def State.bindPlace (s : State) (name : String) (target : Surface.NamedPlace) : State :=
  let fixed := target.inputs.foldl (fun names n => names.insert ("#" ++ n) n) s.bindings
  {s with
    reserved := s.reserved.insert name
    bindings := fixed.insert name target.spelling
    producers := {}
    cursor := {s.cursor with
      placeNames := s.cursor.placeNames.insert name
      fieldNames := s.cursor.fieldNames.insert name target}}

def Callables.missingInput? (calls : Callables) (cursor : Cursor) (t : Token) (destination := false) : Option String := do
  let root ← calls.freeInput? t
  if root.startsWith "%" then
    return s!"pass the frame '{t.text}' to expand as a syntax argument"
  if cursor.hasPlace root then
    return s!"fragment needs an input for '{root}'. Pass a value or place to expand."
  guard (destination && Identifier.valid t.text && t.text != "_")
  if Family.keyword root then return s!"quote the private name as `{root}` where you bind and use it"
  return s!"list '{root}' after local or pass its name as a syntax input"

def State.missingInput? (s : State) (t : Token) (destination := false) :=
  s.calls.missingInput? s.cursor t destination

def State.checkDestination (s : State) (t : Token) : Parse Unit := do
  if let some why := s.missingInput? t true then Surface.parseError t "S_NAME" why

/-- A shadowed slot can have a different source name. A saved index
    for a computed expression may have no name at all. -/
private def State.openingName? (s : State) (place : NamedPlace) : Option String := do
  let visible := s.cursor.placeNames.toList
  let names ← place.inputs.mapM fun slot => do
    let name ← visible.find? fun n => !Identifier.privateName n && (s.bindings[n]?).getD n == slot
    return (slot, name)
  return (place.capture fun slot => (names.lookup slot).getD slot).spelling

/-- Check the destination before giving this invocation its new place. -/
def State.checkLocal (s : State) (t : Token) (opening : Option NamedPlace := none) : Compile Unit := do
  if s.scope.contains t.text || s.logical.inputGroups.widths.contains t.text then
    let message := s!"duplicate local '{t.operandName.text}'"
    if let some place := opening then
      if let some prior := s.cursor.fieldNames[t.text]? then
        match s.openingName? prior, s.openingName? place with
        | some a, some b =>
          if a == b then problem t s!"{message}. Open '{a}' only once."
          problem t s!"{message}. Remove the conflicting openings and use '{a}' or '{b}'."
        | _, _ => problem t s!"{message}. Give each place a distinct alias."
    problem t message
  if s.calls.bodySites.isEmpty || privateName t.text then return
  let supplier? := s.calls.assembler? t
  unless supplier?.isSome && !s.cursor.hasPlace t.text do
    syntaxP (s.checkDestination t)
  if let some calls := s.calls.introduce? t supplier? then
    modify fun st => {st with calls, cursor := {st.cursor with placeVisible := calls.placeVisible}}

def State.binding? (s : State) (key : String) := s.bindings[key]?

/-- Resolve the root once, then follow any fields opened in this scope. -/
def placePath (bindings projections : Std.HashMap String String) (name : String) : String := Id.run do
  let bound := Id.run do
    if bindings.isEmpty then return name
    if let some n := bindings[name]? then return n
    if name.contains '.' then
      if let root :: rest := name.splitOn "." then
        if let some n := bindings[root]? then return ".".intercalate (n :: rest)
    return name
  if projections.isEmpty || !bound.contains '.' then return bound
  let root :: rest := bound.splitOn "." | return bound
  return rest.foldl (fun place field =>
    let path := place ++ "." ++ field
    projections.getD path path) root

@[inline] def State.path (s : State) (name : String) : String :=
  placePath s.bindings s.projections name

/-- Lifted capture parameters follow the written frame. Their operands already
    refer to the declaration's places, even across lexical shadowing. -/
def LocalCall.lender? (calls : Std.HashMap String LocalCall) (target name : String) : Option String := do
  let local_ ← calls[target]?
  let entry := local_.frame.entry
  let captured := entry.drop (entry.length - local_.actuals.length)
  (captured.zip local_.actuals).findSome? fun (f,(actual,_)) => do
    let .slot slot := f | none
    guard (SourceSlots.operandLabel slot.name == SourceSlots.operandLabel name)
    return actual

end Vive.Surface.Frame
