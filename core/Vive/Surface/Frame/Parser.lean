-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE
import Vive.Surface.Frame.Observations
import Vive.Source.Call
import Vive.Source.Selectors
import Vive.Source.Syntax
import Vive.Surface.Frame.TypePolicy
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Tables
import Vive.Surface.Frame.Scalar
import Vive.Surface.Frame.Codes

namespace Vive.Surface.Frame

structure MatchContext where
  subject : String
  doneLabel : String
  nextLabel : String
  fallback : Option String := none
  literals : Option (Array Nat) := some #[]
  results : Option (List (List Nat)) := some []
  arms : Nat := 0
  outsideArm : Option Token := none
  family : Option (String × CodeGroup) := none
  deriving Inhabited

structure LogicalExits where
  qualifier : String := ""
  floatParam : Option String := none
  arithmetic : ArithmeticMode := .checked
  success : List String
  resultDefaults : List Int := []
  failure : List String
  clearSuccess : List String
  clearFailure : List String
  readOnly : Std.HashSet String
  declaration : Source.Line
  openings : List PlaceBinding := []
  inputGroups : Source.InputGroups := {}
  headers : HeaderScope := {}
  deriving Inhabited

def LogicalExits.canComplete (x : LogicalExits) (ok : Bool) (count : Nat) :=
  ok && !x.resultDefaults.isEmpty && count + x.resultDefaults.length == x.success.length

def LogicalExits.complete (x : LogicalExits) (ok : Bool) (es : List Expr) :=
  match es with
  | [] => []
  | e::_ => if x.canComplete ok es.length then es ++ x.resultDefaults.map (defaultLiteral e.site) else es

/-- Read the full constant row used to choose a match prefilter. -/
def literalResults? (exits? : Option LogicalExits) (c : Cursor) : Option (List Nat) := do
  let row ← terminalRow? c
  let some exits := exits? | return row
  unless exits.canComplete true row.length do return row
  guard (exits.resultDefaults.all (· >= 0))
  return row ++ exits.resultDefaults.map Int.toNat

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
  | closure | ambient | exchange
  deriving BEq, Hashable

def WorkerKind.label : WorkerKind → String
  | .closure => "closure"
  | .ambient => "ambient"
  | .exchange => "exchange"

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

structure State where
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

/-- Repeated uses share a private declaration. A module key covers only
    workers independent of the enclosing type parameters. Retain the
    lexical name so source replay can recover the first parent. -/
def internWorker (kind : WorkerKind) (suffix : String)
    (make : WorkerName → State → Except String Source.Declaration) (identity := suffix)
    (moduleKey? : Option String := none) : Compile WorkerName := do
  let s ← get
  let key := (kind,identity)
  if let some worker := s.generated[key]? then return worker
  let worker := s.workerName kind suffix moduleKey?
  let decl ← liftM <| make worker s
  let decl := if moduleKey?.isSome && s.calls.parameters.isEmpty then
      {decl with sourceName? := some (s.workerName kind suffix).stem}
    else decl
  modify fun st => {st with helpers := st.helpers.push decl, generated := st.generated.insert key worker}
  return worker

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

private def fresh : Compile String := do
  let st ← get
  let mut i := st.serial
  while st.reserved.contains s!"_frame{i}" do i := i+1
  modify fun s => {s with serial := i+1}
  return s!"_frame{i}"

def freshLabel := fresh

def State.mark (s : State) := s.closing.head?.map (·.id) |>.getD 0

def closeOnExit (site : Site) (words : List String) (onSuccess := true) : Compile Unit :=
  modify fun s =>
    let id := s.lastClose + 1
    {s with lastClose := id, closing := ⟨id,words,onSuccess,site⟩ :: s.closing}

/-- Fall through new actions in unwind order, stopping at the first
    previously emitted tail or the handler's lexical boundary. -/
def recoveryTarget (target : Recovery) : Compile String := do
  let mut chain := #[]
  let mut resume := target.label
  for step in (← get).closing do
    if step.id == target.keep then break
    let key := (step.id, target)
    if let some label := (← get).cleanups[key]? then
      resume := label
      break
    let label ← freshLabel
    modify fun s => {s with cleanups := s.cleanups.insert key label}
    chain := chain.push (label,step)
  let some (entry,_) := chain[0]? | return resume
  modify fun s => {s with cleanupBodies := s.cleanupBodies.push (chain,resume)}
  return entry

private def failureTarget : Compile (Option String) := do
  let st ← get
  let target ← recoveryTarget (st.recoveryLabel.getD ⟨st.failureLabel,0⟩)
  return if target.isEmpty then none else some target

def State.refusal? (s : State) : Option String :=
  ((Pass.finish failureTarget s).toOption.bind (·.1))

/-- Repeated uses can strengthen a shared capture to exclusive access or
    ownership. Only places resolved in the enclosing lexical scope participate. -/
def captureUse (n : String) (mode : CallMode) : Compile Unit := do
  let st ← get
  unless st.outer.contains n do return
  let previous := st.captures[n]?
  let mode := if mode == .take || previous == some .take then CallMode.take
    else if mode == .edit || previous == some .edit then .edit else .read
  if previous != some mode then
    modify fun s => {s with captures := s.captures.insert n mode}

private def lexicalCall (target : String) (binding : Source.Call) : Compile (Option (String × Source.Call)) := do
  let st ← get
  let closure := st.localCalls[target]?
  let args := binding.operands.getD []
  unless st.outer.isEmpty do
    if let some c := st.calls.find? (Source.Targets.name target) then
      if args.contains "=>" then
        let inputs ← liftM (Source.Call.resultArguments args)
        for (f,(n,dst)) in c.frame.formals.zip inputs do
          if let some out := dst then
            captureUse n .read
            captureUse out .edit
          else captureUse n (c.captureMode f)
      else
        for (f,n) in c.frame.formals.zip args do captureUse n (c.captureMode f)
    if let some fn := closure then
      for (n,mode) in fn.actuals do captureUse n mode
  return closure.map fun fn =>
    (fn.target, {binding with operands := some (args ++ fn.actuals.map Prod.fst)})

/-- Every call spelling resolves the same lexical worker. Preserve the
    policy and both continuations when the call still has textual operands. -/
private def lexicalInstruction (ins : Source.Instruction) : Compile Source.Instruction := do
  match ins with
  | .invoke call =>
    if let some (target,binding) ← lexicalCall call.target call.binding then
      return .invoke {call with target,binding}
  | .text ("drop" :: n :: _) | .text ("clear" :: n :: _) | .text ("move" :: n :: _) =>
    captureUse n .take
  | .text ("pack" :: _ :: args) | .text ("inject" :: _ :: _ :: args) =>
    for n in args do captureUse n .take
  | .text (op :: name :: rest) =>
    if Source.Call.direct op then
      let (args,edge) := rest.span fun s => s != "?" && s != "else" && s != "->"
      if let some (target,binding) ← lexicalCall name (Source.Call.parse args) then
        return .text (op :: target :: (binding.words ++ edge))
  | _ => pure ()
  return ins

private def append (site : Site) (content : Source.Instruction) : Compile Unit := do
  let st ← get
  let content ← if st.outer.isEmpty && st.localCalls.isEmpty then pure content else lexicalInstruction content
  modify fun s => {s with newlyDeclared := [], lines := s.lines.push ⟨site.line,content,s.file,site.column⟩}

def emitCall (site : Site) (target : String) (args : List String) (edge : Core.Check.Continuation) : Compile Unit := do
  let mut next := edge
  if edge matches .propagate then
    if let some label ← failureTarget then next := .otherwise label
  append site (.invoke ⟨target,Source.Call.parse args,next⟩)

def emit (site : Site) (words : List String) : Compile Unit := do
  if words.getLast? == some "?" then
    if let some label ← failureTarget then return ← append site (.ofWords (words.dropLast ++ ["else",label]))
  append site (.ofWords words)

/-- The binary form groups joined refusals and untouched launch refusal.
    Core still checks the complete incoming frame on each of these edges. -/
def emitBranch (site : Site) (words : List String) (yes no : String) : Compile Unit :=
  emit site (words ++ ["->",yes,no] ++ (if words.head? == some "parallel" then [no,no,no] else []))

def State.isScalar (st : State) (ty : String) : Bool :=
  st.shapes.isScalar ty (st.logical.bind (·.floatParam))

def State.singleVisit (st : State) : Bool :=
  !st.pastLabel && st.loopTargets.isEmpty && st.retryLabel.isNone

/-- A fresh slot created for a call result begins vacant each time
    control reaches that declaration. A refusal has the callee's usual
    occupancy, including when a loop revisits the call. -/
def beginResult (site : Site) (slot ty : String) (scratch := false) : Compile Unit := do
  let st ← get
  if st.calls.clearOnReentry st.shapes ty (st.logical.bind (·.floatParam)) st.singleVisit scratch then
    emit site ["clear",slot]

def emitFailure (site : Site) : Compile Unit := do
  let st ← get
  let target := st.recoveryLabel.getD ⟨st.failureLabel,0⟩
  for step in st.closing.takeWhile (·.id != target.keep) do emit site step.words
  if target.label.isEmpty then emit site ["return","err"] else emit site ["jump",target.label]

def closeTo (mark : Nat) (failing := false) : Compile Unit := do
  for step in (← get).closing do
    if step.id == mark then break
    if failing || step.onSuccess then emit step.site step.words

private def localSlot (name ty : String) (source : Option String := none) : Compile Unit := do
  let word := if ty.isEmpty then name else name ++ ":" ++ ty
  let word := source.elim word (fun symbol => word ++ "=" ++ symbol)
  modify fun st => {st with locals := st.locals.push word, types := st.types.insert name ty}

def freshSlot (ty : String) : Compile String := do
  let n ← fresh
  localSlot n ty
  return n

def integerInto (site : Site) (promotion : Option Core.IntDomain) (dst src : String) : Compile Unit := do
  if promotion.any (·.unrestricted) then emit site ["int.bits",dst,src]
  else emit site ["int.cast",dst,src,"?"]

def promoteInteger (site : Site) (src ty : String) (domain : Core.IntDomain) : Compile String := do
  let out ← freshSlot ty
  integerInto site (some domain) out src
  return out

def freshWord := freshSlot "word"

/-- A nonzero test consumes this word before either continuation runs.
    The final operator runs after both operands finish. No loan or cleanup
    names this word, and concurrent workers have their own frames. -/
def conditionWord : Compile String := do
  if let some dst := (← get).conditionSlot then return dst
  let dst ← freshWord
  modify fun s => {s with conditionSlot := some dst}
  return dst

/-- Introduce a lexical name after its backing slot has been selected. -/
def nameLocal (name : Token) (n : String) (localOnly := true) : Compile Unit := do
  if (← get).scope.contains name.text then problem name s!"duplicate local '{name.text}'"
  modify fun s => {s with
    newlyDeclared := if localOnly then n :: s.newlyDeclared else s.newlyDeclared
    -- An implicit destination need not occur among the reserved source tokens.
    reserved := s.reserved.insert name.text
    bindings := s.bindings.insert name.text n
    scope := s.scope.insert name.text
    cursor := {s.cursor with placeNames := s.cursor.placeNames.insert name.text, fieldNames := s.cursor.fieldNames.erase name.text}}

def localStorage (name : Token) (ty : String) (source : Option String := none) : Compile String := do
  let st ← get
  let n ← if st.nested || st.types.contains name.text || privateName name.text then fresh else pure name.text
  localSlot n ty source
  if source.isNone then modify fun s => {s with newlyDeclared := n :: s.newlyDeclared}
  return n

def declare (name : Token) (ty : String) (source : Option String := none) : Compile String := do
  let n ← localStorage name ty source
  nameLocal name n false
  return n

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
  unless n.text.contains '.' || (← get).cursor.hasPlace n.text do
    let place ← if privateName n.text then fresh else pure dst
    localSlot place ty
    modify fun s => {s with
      newlyDeclared := place :: s.newlyDeclared
      scope := if s.nested then s.scope else s.scope.insert n.text
      cursor := {s.cursor with procedureNames := s.cursor.procedureNames.insert n.text place}}
    return place
  return dst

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

def fallsThrough : Compile Bool := do
  let some line := (← get).lines.back? | return true
  return match line.words.head? with
    | some "return" | some "jump" | some "fault" | some "tail" => false
    | _ => true

def withScope (action : Compile α) : Compile α := do
  let {bindings,scope,nested,closing,recoveryLabel,calls,localCalls,cursor := {placeNames, fieldNames,values?,..},..} ← get
  modify fun s => {s with scope := {},nested := true}
  let result ← action
  modify fun s => {s with
    bindings, scope, nested, closing, recoveryLabel, calls, localCalls
    cursor := {s.cursor with placeNames, fieldNames,values?}}
  return result

def scopedBody (body : Compile Unit) : Compile Unit := withScope do
  -- Retain the mark alone. Keeping the state alive copies the output on each block.
  let keep ← State.mark <$> get
  body
  if (← get).mark != keep && (← fallsThrough) then closeTo keep

/-- Only the base and index/count slots of a window are local references.
    Field paths and type arguments otherwise preserve their source spelling. -/
@[specialize] def mapArgument [Monad m] (read : String → m String) (s : String) : m String := do
  if let [base,rest] := s.splitOn "[" then
    if rest.endsWith "]" then
      let indexes ← (rest.dropRight 1 |>.splitOn ",").mapM read
      return (← read base) ++ "[" ++ String.intercalate "," indexes ++ "]"
  read s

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

/-- Only names visible in the caller can denote its existing storage.
    A compound or quoted operand can name a slot that no token reserved. -/
def readOperand (cursor : Cursor) (hidden : String → Bool) (stops : List String) : Parse String := do
  let site ← Surface.peek
  let word ← parseWord stops
  if cursor.hasPlace word then return word
  mapArgument (fun path => do
    let root := path.takeWhile (· != '.')
    if path != root then
      let fields := path.splitOn "."
      if let some (.integer n) := cursor.endpoint? root fields.getLast! (fun () => ".".intercalate fields.dropLast) then
        return toString n
    if !cursor.hasPlace root && hidden root then
      syntaxError site s!"no visible place '{root}'"
    return selectedPath cursor.values? path) word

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

/-- The frame reader has reserved the body's token spellings for fresh
    names. Only matching type families need a provider query. A short
    procedure chosen from an open family can also become a constructor. -/
private def State.typeQueries (s : State) (header : Option (List String)) : Option (List String) := Id.run do
  let types := s.calls.nominals
  let mut seen := s.missingTypes.insertMany (header.getD [])
  if !types.prefixes.isEmpty then
    for name in s.reserved do
      let call := s.missingCalls.contains name || s.missingTypes.contains name
      seen := types.queries name seen call
  return if seen.isEmpty then none else some seen.toList

def State.procedureBody (s : State) (declaration : Source.Declaration) : Source.Declaration := Id.run do
  let start := s.cursor.tokens[0]!.toSite
  let file := s.file
  let mut lines := #[]
  if !s.locals.isEmpty then lines := lines.push ⟨start.line,"locals" :: s.locals.toList,file,start.column⟩
  if s.matchGuards.isEmpty then lines := lines ++ s.lines
  else
    for h : i in [:s.lines.size] do
      if let some guardLines := s.matchGuards[i]? then lines := lines ++ guardLines
      lines := lines.push s.lines[i]
  return {declaration with
    body := lines
    labelPlaces := s.labelPlaces
    wordArithmetic := s.logical.map (·.arithmetic)
    missingCalls? := if s.missingCalls.isEmpty then none else some s.missingCalls.toList
    missingTypes? := s.typeQueries declaration.missingTypes?
    memberLookups? := if s.memberLookups.isEmpty then none else some s.memberLookups.toList}

end Vive.Surface.Frame
