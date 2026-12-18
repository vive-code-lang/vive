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

/-- A later yield can determine that earlier scalar loans supply values.
    Save each operand's completion so its read precedes the next edit. -/
structure YieldPoint where
  offset : Nat
  site : Site
  loan : String
  handler? : Option Nat := none
  drop? : Option String := none

/-- A late scalar snapshot reads at the operand and releases its owner at the arm exit. -/
def YieldPoint.action (p : YieldPoint) (dst : String) : String × List String :=
  match p.drop? with
  | some slot => ("drop",[slot])
  | none => ("dup",[dst,p.loan])

structure YieldReads where
  points : List YieldPoint := []
  values : List (String × String) := []

def YieldReads.copies (r : YieldReads) : List (YieldPoint × String) :=
  if r.values.isEmpty then [] else r.points.filterMap fun p =>
    (r.values.lookup p.loan).map (p,·)

/-- Each backing owner has a storage type and a slot, in acquisition order. -/
abbrev OwnerSlots := List (String × String)

def unevenOwners : String :=
  "Borrowing arms must keep the same fresh owner types in the same order. Bind the owners before the choice."

structure YieldJoin where
  label : String
  homes : List (String × OwnerSlots) := []
  yields : Nat := 0
  retained : List String := []

/-- A yield closes the innermost match value or resident edit. -/
inductive BlockValue where
  | resident
  | exit (ok : Bool)
  | slots (names : Array Token) (places : Array (Option String)) (join : YieldJoin) (keep : Nat)
      (inferred : Option YieldReads)

def BlockValue.reads? : BlockValue → Option YieldReads
  | .slots _ _ _ _ reads => reads
  | _ => none

def BlockValue.join? : BlockValue → Option YieldJoin
  | .slots _ _ join .. => some join
  | _ => none

def BlockValue.lenders? (b : Option BlockValue) (dst : String) :=
  b.bind fun block => block.join?.bind (·.homes.lookup dst)

def BlockValue.yielded (destinations : Array String) : BlockValue → BlockValue
  | .slots names _ join keep reads => Id.run do
    let mut homes := join.homes
    unless homes.isEmpty do
      for n in names, dst in destinations do
        if n.text == "_" then homes := homes.filter (·.1 != dst)
    return .slots names (destinations.map some) {join with homes, yields := join.yields+1} keep reads
  | b => b

def BlockValue.owners (result : Option BlockValue) : Except String (List String) := do
  let some (.slots _ _ join _ reads) := result | return []
  let mut owners := []
  for (dst,homes) in join.homes do
    if reads.any (fun r => (r.values.lookup dst).isSome) then continue
    for (_,slot) in homes do
      unless join.retained.count slot == join.yields do throw unevenOwners
      owners := slot :: owners
  return owners.reverse

/-- Only the temporary owners lent to the result survive the call. -/
def BlockValue.lent (dst : String) (since : Nat) (steps : List Close) (types : Std.HashMap String String) :
    BlockValue → BlockValue
  | .slots names ps join keep reads => Id.run do
    let mut homes := []
    for step in steps do
      if step.id ≤ since then break
      if let ["drop",slot] := step.words then
        if step.onSuccess then homes := (types[slot]!,slot) :: homes
    let join := if homes.isEmpty then join else {join with homes := join.homes ++ [(dst,homes)]}
    return .slots names ps join keep reads
  | b => b

def BlockValue.afterYield (i : Nat) (site : Site) (slot : String) (drop? : Option String := none) : BlockValue → BlockValue
  | .slots names ps join keep reads =>
    let join := drop?.elim join fun owner => {join with retained := owner :: join.retained}
    .slots names ps join keep (reads.map fun r => {r with points := ⟨i,site,slot,none,drop?⟩ :: r.points})
  | b => b

/-- Keep the exact release order while a later scalar yield can still change the joined role. -/
def YieldJoin.close [Monad m] (join : YieldJoin) (keep : Nat) (steps : List Close)
    (settle : Close → m Unit) (defer : Site → String → String → m Unit) : m Unit := do
  for step in steps do
    if step.id == keep then break
    unless step.onSuccess do continue
    if let ["drop",slot] := step.words then
      if let some (dst,_) := join.homes.find? (fun row => row.2.any (·.2 == slot)) then
        defer step.site dst slot
        continue
    settle step

/-- A refusal handler moves to its own command buffer after lowering.
    Its new yield positions stay relative to that buffer. -/
def BlockValue.savedHandler (before : Option BlockValue) (index : Nat) : BlockValue → BlockValue
  | .slots names ps join keep (some reads) =>
      let prior := (before.bind (·.reads?)).map (·.points) |>.getD []
      let inside := reads.points.take (reads.points.length - prior.length)
      let points := inside.map (fun p => {p with handler? := p.handler? <|> some index}) ++ prior
      .slots names ps join keep (some {reads with points})
  | b => b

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

structure State.Procedure where
  procedure : String := ""
  shapes : RecordShapes := {}
  /-- Absent spellings, newest first. Frame snapshots share this list. -/
  missingCalls : List String := []
  tables : Tables := {}
  logical : LogicalExits
  placeTypes : PlaceTypes := {}
  signature : Source.Signature
  file : Option String
  codes : Codes := {}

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

inductive ProducerQuery where
  | ordinary
  | written (query : WrittenQuery)
  | worker (read : Bool)
  deriving BEq, Hashable

structure ProducerType where
  token : Token
  operands : Array Expr
  known : OperandType
  fields? : Option (List (Expr × String)) := none
  worker? : Option TypeNet.Producer := none

/-- Restored together on leaving a lexical block. -/
structure State.Scope where
  bindings : Std.HashMap String String := {}
  scope : Std.HashSet String := {}
  scopeNames : List Source.ScopedPlace := []
  nested : Bool := false
  closing : List Close := []
  recoveryLabel : Option Recovery := none
  calls : Callables := {}
  localCalls : Std.HashMap String LocalCall := {}
  /-- Projected types and written arguments within this statement's lexical scope. -/
  producers : Std.HashMap (Nat × Nat × ProducerQuery) ProducerType := {}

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

/-- A temporary backing owner is an input or comes from a nested choice. -/
inductive LenderSlot where
  | input (site : Site) (formal : String)
  | parent (site : Site) (index : Nat)
  deriving BEq

abbrev LenderRow := List (LenderSlot × String)

/-- Fresh owners backing the selected result share storage across arms. -/
structure ChoiceLenders where
  result : String
  slots : LenderRow
  aliases : List (Site × List (String × String))
  nested : List ((Expr × String) × LenderRow)

def ChoiceLenders.receives (p : ChoiceLenders) (dst : String) :=
  p.result == dst || p.slots.any (·.2 == dst)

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

structure State.Storage where
  wordTemps : Array String := #[]
  reserved : Std.HashSet String := {}
  scopedPlaces : List Source.ScopedPlace := []
  /-- Labels for fresh storage. Arm-specific names of an existing place stay lexical. -/
  slotLabels : List (String × String) := []
  projections : Std.HashMap String String := {}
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

def State.missingInput? (s : State) (t : Token) (destination := false) : Option String := do
  let root ← s.calls.freeInput? t
  if root.startsWith "%" then
    return s!"pass the frame '{t.text}' to expand as a syntax argument"
  if s.cursor.hasPlace root then
    return s!"fragment needs an input for '{root}'. Pass a value or place to expand."
  guard (destination && Identifier.valid t.text && t.text != "_")
  if Family.keyword root then return s!"quote the private name as `{root}` where you bind and use it"
  return s!"list '{root}' after local or pass its name as a syntax input"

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
