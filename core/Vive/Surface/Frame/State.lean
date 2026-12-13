-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Pending
import Vive.Surface.Syntax.Cursor
import Vive.Surface.Frame.Observations
import Vive.Surface.Frame.Tables

/-! Lexical bindings and context for a framed body. Reading a token
    advances only the cursor in the current compilation state. -/
namespace Vive.Surface.Frame

structure MatchContext where
  subject : String
  doneLabel : String
  nextLabel : String
  fallback : Option String := none
  literals : Option (List Nat) := some []
  results : Option (List (List Nat)) := some []
  arms : Nat := 0
  outsideArm : Option Token := none
  family : Option (String × CodeGroup) := none
  deriving Inhabited

def CodeSymbols.valueNames? (members : CodeSymbols) (shapes : RecordShapes) (calls : Callables)
    (logical : Option LogicalExits) : Option ValueNames :=
  if members.index matches .none then Option.none
  else some {
    find? := members.find?
    column? := members.column?
    reflects := fun n => (n == "maskof" || n == "nameof") &&
      !calls.contains n && (calls.localTarget? n).isNone && (shapes.lookup? (calls.nominals.resolve n)).isNone &&
      !logical.any (fun l => !l.qualifier.isEmpty && calls.lexical (l.qualifier ++ n)) }

/-- Actions for places whose lifetime ends at a structured scope boundary.
    A moved record is restored on refusal alone. -/
structure Close where
  id : Nat
  words : List String
  onSuccess : Bool
  site : Site

structure Recovery where
  label : String
  keep : Nat
  deriving BEq, Hashable

/-- A lexical closure fixes the actual captured places at its declaration,
    even when later scopes shadow their names. -/
structure LocalCall where
  target : String
  actuals : List (String × CallMode)
  deriving Inhabited

/-- Preserve a nested body's original command positions before any
    match guards or declarations are inserted. Only proof queries retain it. -/
structure ObservedBody where
  locals : Array String
  lines : Array Source.Line
  matchGuards : Std.HashMap Nat (Array Source.Line)
  expressions : Observed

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

/-- A concrete callee fixes its unprojected formals. The selected row type
    and arguments identify an editor using just one resident and no window. -/
def callEditorKey? (calls : Callables) (target row : String) (args : List String) (whole : Bool) : Option String := do
  guard whole
  let proc ← calls.find? target
  guard proc.typeParams.isEmpty
  let selected := (proc.frame.formals.zip args).filterMap fun (f,actual) =>
    if f.name == actual then none else some [f.name,actual]
  return "call_" ++ editorKey target ([row] :: selected) none

structure WorkerName where
  stem : String
  declaration : String
  target : String

abbrev WorkerNames := Std.HashMap (WorkerKind × String) WorkerName

/-- First uses of the caller's initially vacant places, up to the last
    instruction inspected for a direct result binding. -/
structure VacantOutputs where
  locals : Nat := 0
  through : Nat := 0
  names : Std.HashSet String
  deriving Inhabited

/-- Joined results are ordinary places. An independent empty, non-forgettable
    product records the obligation to observe them along every ordinary path. -/
structure Observation where
  ticket : String
  results : List String

structure State where
  observations : Std.HashMap String Observation := {}
  observed : Option ObservedFrame := none
  procedure : String := ""
  ambientArithmetic : Bool := false
  localCalls : Std.HashMap String LocalCall := {}
  helpers : Array Source.Declaration := #[]
  generated : WorkerNames := {}
  outer : Std.HashSet String := {}
  captures : Std.HashMap String CallMode := {}
  placeTypes : PlaceTypes := {}
  calls : Callables := {}
  missingCalls : Std.HashSet String := {}
  missingTypes : Std.HashSet String := {}
  memberLookups : Std.HashSet (Core.Ty × String) := {}
  tables : Tables := {}
  matchStack : List MatchContext := []
  matchGuards : Std.HashMap Nat (Array Source.Line) := {}
  logical : Option LogicalExits := none
  shapes : RecordShapes := {}
  closing : List Close := []
  lastClose : Nat := 0
  projections : Std.HashMap String String := {}
  cursor : Cursor
  signature : Source.Signature
  file : Option String
  lines : Array Source.Line := #[]
  locals : Array String := #[]
  conditionSlot : Option String := none
  bindings : Std.HashMap String String := {}
  labelPlaces : List (String × List (String × String)) := []
  labelCleanup : List (String × Source.LabelCleanup) := []
  types : Std.HashMap String String := {}
  scope : Std.HashSet String := {}
  nested : Bool := false
  reserved : Std.HashSet String := {}
  assignmentTargets : Option (Std.HashSet String) := none
  vacantOutputs? : Option VacantOutputs := none
  newlyDeclared : List String := (signature.formals.filter (!·.live)).map (·.name)
  pastLabel : Bool := false
  loopTargets : List (String × String × Nat) := []
  failureLabel : String := ""
  recoveryLabel : Option Recovery := none
  retryLabel : Option Recovery := none
  cleanups : Std.HashMap (Nat × Recovery) String := {}
  cleanupBodies : Array (Array (String × Close) × String) := #[]
  serial : Nat := 0
  codes : Codes := {}

abbrev Compile := Pass State

/-- A physical place can become visible across a jump from later in
    the source. Detect collisions using the completed storage table. -/
def State.checkMembers (s : State) : Except String Unit := do
  for (name,site) in s.cursor.usedMembers do
    if s.types.contains name then
      failAt s.cursor.path site.toSite "S_SYNTAX"
        s!"bare code '{name}' also names a place in this frame. Use '::{name}' or rename the place"

/-- Prefix shared by worker generation and lookup of its lexical parent. -/
def workerPrefix (kind : WorkerKind) (base : String) := "_" ++ kind.label ++ "_" ++ Identifier.component base ++ "_"

/-- Lift a worker in its caller's type scope. The declaration retains the
    bounds on parameters and the call supplies just their names. -/
def State.workerName (s : State) (kind : WorkerKind) (suffix : String) (moduleKey? : Option String := none) : WorkerName := Id.run do
  let name := s.procedure.takeWhile (· != '<')
  let shared? := if kind == .ambient then some suffix
    else if s.calls.parameters.isEmpty then moduleKey? else none
  let mut stem := match shared? with
    | some key => "_" ++ kind.label ++ "_module_" ++ key
    | none => workerPrefix kind name ++ suffix
  while s.calls.contains stem do stem := stem ++ "_"
  let args := s.calls.parameters
  let target := if args.isEmpty then stem else stem ++ "<" ++ String.intercalate "," args ++ ">"
  return ⟨stem, stem ++ s.procedure.drop name.length, target⟩

@[inline] def syntaxP (p : Parse α) : Compile α := fun st =>
  match p st.cursor with
  | .ok a c => .ok a {st with cursor := c}
  | .error e _ => .error e st

@[inline] def peek := syntaxP Surface.peek
@[inline] def peekAt (n : Nat) := syntaxP (Surface.peekAt n)
@[inline] def take := syntaxP Surface.take
@[inline] def expect (s : String) := syntaxP (Surface.expect s)
@[inline] def accept (s : String) := syntaxP (Surface.accept s)
def problem (t : Token) (msg : String) : Compile α := syntaxP (Surface.syntaxError t msg)

def State.isScalar (st : State) (ty : String) : Bool :=
  st.shapes.isScalar ty (st.logical.bind (·.floatParam))

def State.singleVisit (st : State) : Bool :=
  !st.pastLabel && st.loopTargets.isEmpty && st.retryLabel.isNone

/-- The non-source name fixes the physical root across lexical shadows.
    Both paths vanish before Core, including the short name used by frame calls. -/
def State.bindPlace (s : State) (name : String) (target : Surface.NamedPlace) : State :=
  let fixed := target.inputs.foldl (fun names n => names.insert ("#" ++ n) n) s.bindings
  {s with
    reserved := s.reserved.insert name
    bindings := fixed.insert name target.spelling
    cursor := {s.cursor with
      placeNames := s.cursor.placeNames.insert name
      fieldNames := s.cursor.fieldNames.insert name target}}

def State.binding? (s : State) (key : String) := boundPlace? s.bindings s.cursor.procedureNames key

/-- Resolve the root once, then follow any fields opened in this scope. -/
def State.path (s : State) (name : String) : String := Id.run do
  let bound := Id.run do
    if let some n := s.binding? name then return n
    if name.contains '.' then
      if let root :: rest := name.splitOn "." then
        if let some n := s.binding? root then return ".".intercalate (n :: rest)
    return name
  if s.projections.isEmpty || !bound.contains '.' then return bound
  let root :: rest := bound.splitOn "." | return bound
  return rest.foldl (fun place field =>
    let path := place ++ "." ++ field
    s.projections.getD path path) root

end Vive.Surface.Frame
