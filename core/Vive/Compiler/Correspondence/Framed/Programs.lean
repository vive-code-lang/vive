-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Commands
import Vive.Compiler.Correspondence.Framed.Boundaries
import Vive.Compiler.Correspondence.Framed.ClosureFrames
import Vive.Compiler.Correspondence.Framed.IndexedSyntax
import Vive.Compiler.Correspondence.Framed.Indexed.CellSyntax
import Vive.Compiler.Correspondence.Framed.Conditions
import Vive.Compiler.Correspondence.Framed.Membership.Syntax
import Vive.Compiler.Correspondence.Framed.RangeSyntax
import Vive.Compiler.Correspondence.Framed.Repeat.Syntax
import Vive.Compiler.Correspondence.Framed.PairCall.Syntax
import Vive.Compiler.Correspondence.Framed.ReturnSyntax

/-! Interpret a framed body as named actions and symbolic continuations.
    Lexical references are resolved before physical slot placement. The
    meaning supplies its own locals and labels, so the selected worker
    contributes no instructions or bindings to this interpretation. -/
namespace Vive.Compiler.Correspondence.Framed

open Core (Result)
open Core.Check (Continuation)
open Surface (Site)
open Surface.Frame (Close)

inductive Command where
  | label (place : String)
  | goto (place : String)
  | effect (operator : String) (operands : List String) (edge : Continuation)
  | finish (ok : Bool)

def Command.instruction : Command → Source.Instruction
  | .label name => .text [name ++ ":"]
  | .goto name => .text ["jump", name]
  | .effect operator args edge => Source.Instruction.ofWords (operator :: args ++ edge.words)
  | .finish ok => .text ["return", if ok then "ok" else "err"]

structure Program where
  origin : FrameOrigin := .authored
  scopePath : List Nat := []
  editors : Array EditCall.Plan := #[]
  pairs : Array PairCall.Plan := #[]
  repeats : Array Repeat.Plan := #[]
  ranges : Array RangeSite := #[]
  exits : Array ReturnSite := #[]
  calls : Array InvocationPlan := #[]
  views : Array Indexed.Views.Query := #[]
  fieldReads : Array Indexed.Fields.Query := #[]
  residentReads : Array Indexed.Residents.Query := #[]
  lookups : Array Indexed.Cells.Query := #[]
  stores : Array Indexed.Store := #[]
  windows : Array Windows.Plan := #[]
  conditions : Array Condition.Site := #[]
  members : Array Collection.Site := #[]
  locals : Array (String × String) := #[]
  commands : Array (Site × Command) := #[]
  calculations : Array Surface.Frame.Calculation := #[]
  reads : Array Surface.Frame.ScalarRead := #[]
  predicates : Array Surface.Frame.Predicate := #[]

def Program.lines (p : Program) (file : String) : Array Source.Line :=
  p.commands.map fun (site, c) => ⟨site.line, c.instruction, some file, site.column⟩

/-- Core resolves the primitive operands, indexed fields, call grants
    and frame layouts of the interpreted actions in the ordinary way. -/
def Program.script (p : Program) (s : Frame.Source) (input : Core.Checked) (name origin : String) : Result Frame.Script := do
  let s := {s with signature := p.origin.signature s.signature}
  let counts ← s.resolveCounts (p.ranges.map RangeSite.count)
  let script ← Frame.scriptFrom s input name origin (p.locals.map fun (n, ty) => n ++ ":" ++ ty) (p.lines origin)
    p.calculations {} p.reads p.predicates counts
  return {script with loans := ← outstanding script p.calls}

/-- Names occurring in the enclosing block or its live and vacant
    formals. Quoted names are compared by their decoded spelling. -/
def spellings (src : Frame.Source) :=
  (src.signature.formals.map (·.name)) ++ src.body.tokens.toList.map Surface.Frame.symbolText

/-- Private places need identifier-shaped roots so a nested field
    remains addressable. Take the longest reserved extension required
    by any lexical spelling. -/
def reserve (stem key : String) : String :=
  let fresh := Core.KeyLower.freshPrefix key
  if fresh.length > stem.length then fresh else stem

def privatePrefix (names : List String) := names.foldl reserve (Core.KeyLower.freshPrefix "")

structure Context where
  source : Frame.Source
  origin : String
  calls : Surface.Frame.Callables
  clearSuccess : List String
  clearFailure : List String
  shared : Thunk (Std.HashSet String)
  privateStem : {stem : String // stem = privatePrefix (spellings source)}
  localCalls : Std.HashMap String Surface.Frame.LocalCall

structure Scope where
  ambient : Bool := false
  inner : Bool := false
  names : Names := {}
  declared : Std.HashSet String := {}
  closing : List Close := []
  rescue : Rescue := {}
  retry : Option Rescue := none
  loop : Option (String × String × Nat) := none
  fieldNames : Surface.NamedPlaces := {}

structure Environment where
  scope : Scope := {}
  vacantOutputs? : Option Surface.Frame.VacantOutputs := none
  newlyDeclared : List String := []
  pastLabel : Bool := false
  implicitPlaces : Std.HashSet String := {}
  types : Std.HashMap String String := {}
  conditionSlot : Option String := none
  labelCount : Nat := 0
  propagated : Bool := false
  lastClose : Nat := 0
  routes : Std.HashMap (Nat × Option String) String := {}
  pending : Array (Array (String × Close) × Option String) := #[]
  uses : Requests := {}
  workers : Array (String × Program) := #[]
  generated : Surface.Frame.WorkerNames := {}
  helperCount : Nat := 0
  nextChild : Nat := 0
  program : Program := {}
  columns : Surface.Frame.Tables := {}

abbrev Read := ReaderT Context (StateT Environment (Except String))

def initial (source : Frame.Source) (origin : String) : Context × Environment := Id.run do
  let sig := source.signature
  let declared := sig.formals
  let types := declared.map (fun f => (f.name, source.types.resolve ((f.type <|> sig.resultType f.name).getD "word")))
  let types := Std.HashMap.ofList types
  let scalar := fun x =>
    let ty := types.getD x ""
    ["word", "bool"].contains ty || source.environment.shapes.fixedInteger ty
  let clearSuccess := source.body.logical.elim [] (fun l => l.clearSuccess.filter scalar)
  let clearFailure := source.body.logical.elim [] (fun l => l.clearFailure.filter scalar)
  let calls := source.environment.calls.enter source.declaration.procedure.get!.name
  let scope : Scope := {ambient := source.body.logical.any (·.arithmetic.ambient)}
  return (⟨source, origin, calls, clearSuccess, clearFailure, Thunk.pure {}, ⟨_,rfl⟩, {}⟩,
          {types, scope, newlyDeclared := (declared.filter (!·.live)).map (·.name)
           implicitPlaces := Std.HashSet.ofList (declared.map (·.name))})

def Context.workerName (ctx : Context) (kind : Surface.Frame.WorkerKind) (suffix : String)
    (moduleKey? : Option String := none) : Surface.Frame.WorkerName :=
  let state : Surface.Frame.State := {
    procedure := ctx.source.declaration.procedure.get!.name
    cursor := {path := ctx.origin,tokens := #[]}, signature := ctx.source.signature, file := none
    calls := ctx.calls}
  state.workerName kind suffix moduleKey?

/-- Repeated uses of a path or ambient operation name one worker.
    The ordinal is shared with later local function declarations. -/
def internAs (kind : Surface.Frame.WorkerKind) (suffix identity : String)
    (moduleKey? : Option String := none) : Read (Surface.Frame.WorkerName × Bool) := do
  let key := (kind,identity)
  if let some w := (← get).generated[key]? then return (w,false)
  let w := (← read).workerName kind suffix moduleKey?
  modify fun s => {s with generated := s.generated.insert key w, helperCount := s.helperCount+1}
  return (w,true)

def intern (kind : Surface.Frame.WorkerKind) (suffix : String) := internAs kind suffix suffix (some suffix)

def request (place : String) (mode : Surface.Frame.CallMode) : Read Unit := do
  unless (← get).uses.outer.isEmpty do
    modify fun s => {s with uses := s.uses.add place mode}

private def mention (place : String) : Read Unit := do
  unless (← get).uses.outer.isEmpty do
    let root := (place.splitOn "[").head!
    request (root.splitOn ".").head! .read

def name (place : String) : Read String := do
  let n := (← get).scope.names.place place
  mention n
  return n

def Environment.hasPlace (s : Environment) (key : String) : Bool :=
  s.scope.declared.contains key || s.implicitPlaces.contains key

/-- A physical root may have a different type from a local shadow.
    Only source spellings need lexical resolution. -/
def typeOf (place : String) : Read (Option String) := do
  return (← read).source.environment.shapes.placeType? (← get).types place

def nameType (key : String) : Read (Option String) := do
  let ty ← typeOf (← name key)
  let st ← get
  let shapes := (← read).source.environment.shapes
  return ty <|> shapes.indexedAliasType? st.scope.fieldNames key

def slot (place ty : String) : Read String := do
  modify fun st =>
    {st with program := {st.program with locals := st.program.locals.push (place, ty)},
             types := st.types.insert place ty}
  return place

def temporary (ty : String := "word") : Read String := do
  let state ← get
  slot ((← read).privateStem.val ++ toString state.program.locals.size) ty

def nameLocal (key place : String) (vacant := true) : Read Unit :=
  modify fun e =>
    let bound := e.scope.names.bindings.insert key place
    {e with newlyDeclared := if vacant then place :: e.newlyDeclared else e.newlyDeclared,
            scope := {e.scope with names := {e.scope.names with bindings := bound},
                                   declared := e.scope.declared.insert key,
                                   fieldNames := e.scope.fieldNames.erase key}}

/-- Fix the physical path for both expression reads and forwarded operands. -/
def Scope.bindPlace (s : Scope) (key : String) (target : Surface.NamedPlace) : Scope :=
  let fixed := target.inputs.foldl (fun names n => names.insert ("#" ++ n) n) s.names.bindings
  let bindings := fixed.insert key target.spelling
  {s with names := {s.names with bindings}, declared := s.declared.insert key,
          fieldNames := s.fieldNames.insert key target}

/-- Both readers keep the same physical receiver, including an empty field path. -/
theorem Scope.bindPlace_agrees (scope : Scope) (frame : Surface.Frame.State)
    (env : scope.names = Framed.names frame) (syntax_ : scope.fieldNames = frame.cursor.fieldNames) :
    (scope.bindPlace key target).names = Framed.names (frame.bindPlace key target) ∧
    (scope.bindPlace key target).fieldNames = (frame.bindPlace key target).cursor.fieldNames := by
  simp only [Scope.bindPlace, env, syntax_, Framed.names, Surface.Frame.State.bindPlace, and_self]

def localStorage (key ty : String) : Read String := do
  let env ← get
  -- An inferred field or result can have a spelling absent from the source tokens.
  let privateName := key.startsWith (← read).privateStem.val || Surface.Frame.privateName key
  let place ← if env.scope.inner || env.types.contains key || privateName then temporary ty else slot key ty
  modify fun s => {s with newlyDeclared := place :: s.newlyDeclared}
  return place

def introduce (key ty : String) : Read String := do
  let place ← localStorage key ty
  nameLocal key place false
  return place

def ensure (key ty : String) : Read String := do
  let dst ← name key
  request dst .edit
  if dst.contains '.' || (← get).types.contains dst then return dst
  modify fun st => {st with newlyDeclared := dst :: st.newlyDeclared, implicitPlaces := st.implicitPlaces.insert key}
  slot dst ty

def label : Read String := do
  let n := (← get).labelCount
  modify fun s => {s with labelCount := n + 1}
  return s!"(edge {n})"

def append (site : Site) (command : Command) : Read Unit :=
  modify fun s => {s with
    newlyDeclared := if command matches .label _ then s.newlyDeclared else []
    program := {s.program with commands := s.program.commands.push (site, command)}}

def mark (s : Site) (l : String) := append s (.label l)
def goto (s : Site) (l : String) := append s (.goto l)

/-- Reuse a position when consecutive operands emit no actions. -/
def checkpoint (site : Site) : Read String := do
  if let some (_, .label name) := (← get).program.commands.back? then return name
  let tag ← label
  mark site tag
  return tag

def Scope.enter (s : Scope) (step : Close) : Scope :=
  {s with closing := step :: s.closing, rescue := s.rescue.enter step, retry := s.retry.map (·.enter step)}

def register (site : Site) (words : List String) (onSuccess := true) : Read Unit :=
  modify fun s =>
    let id := s.lastClose + 1
    {s with lastClose := id, scope := s.scope.enter ⟨id,words,onSuccess,site⟩}

def Environment.refusal? (s : Environment) : Option String :=
  let rescue := s.scope.rescue
  match rescue.closing with
  | [] => rescue.target <|> if s.propagated then some "(ordinary refusal)" else none
  | step :: _ => s.routes[(step.id,rescue.target)]?

/-- Keep a new refusal prefix contiguous. Any of its labels can
    become the shared tail of a later refusal. -/
private def edges (target : Option String) (steps : List Close) : Read (Option String) := do
  let mut group := #[]
  let mut tail := target
  for step in steps do
    let key := (step.id, target)
    if let some dest := (← get).routes[key]? then
      tail := some dest
      break
    let dest ← label
    modify fun s => {s with routes := s.routes.insert key dest}
    group := group.push (dest,step)
  let some (first,_) := group[0]? | return tail
  modify fun s => {s with pending := s.pending.push (group,tail)}
  return some first

def Rescue.route (r : Rescue) : Read String := do
  if let some dest ← edges r.target r.closing then return dest
  modify fun s => {s with propagated := true}
  return "(ordinary refusal)"

def failure : Read String := do (← get).scope.rescue.route

/-- Free operands identify the enclosing places visible to a local
    function. Its direct calls also request all transitively captured
    inputs in the modes of their originating closure. -/
private def captureModes (op : String) (args : List String) : Read Unit := do
  let callees := Source.Targets.indices (op :: args)
  for (arg, i) in args.zipIdx do
    unless callees.contains (i+1) || Source.selector op (i+1) do mention arg
  match op, args with
  | "move", x :: _ | "drop", x :: _ | "clear", x :: _ => request x .take
  | "pack", _ :: fields | "inject", _ :: _ :: fields =>
    for x in fields do request x .take
  | _, target :: actuals =>
    unless Source.Call.direct op do return
    let ctx ← read
    if let some sig := ctx.calls.find? (Source.Targets.name target) then
      let inputs ← liftM (Source.Call.resultArguments ((Source.Call.parse actuals).operands.getD []))
      for (f,(n,dst)) in sig.frame.formals.zip inputs do
        if let some output := dst then
          request n .read
          request output .edit
        else request n (sig.captureMode f)
    if let some worker := ctx.localCalls[target]? then
      for (n, mode) in worker.actuals do request n mode
  | _, _ => pure ()

private def liftedOperands (ctx : Context) (op : String) (args : List String) : List String := Id.run do
  unless !ctx.localCalls.isEmpty && Source.Call.direct op do return args
  let target :: actuals := args | return args
  let some worker := ctx.localCalls[target]? | return args
  let binding := Source.Call.parse actuals
  let ps := binding.operands.getD [] ++ worker.actuals.map Prod.fst
  return worker.target :: {binding with operands := some ps}.words

def effect (site : Site) (op : String) (operands : List String) (edge : Continuation := .next) : Read Unit := do
  let route ← match edge with
    | .propagate => do pure (Continuation.otherwise (← failure))
    | other => pure other
  unless (← get).uses.outer.isEmpty do captureModes op operands
  append site (.effect op (liftedOperands (← read) op operands) route)

private def close (site : Site) (step : Close) : Read Unit :=
  effect site step.words.head! step.words.tail

def closeTo (keep : Nat) (failing := false) : Read Unit := do
  let steps := (← get).scope.closing.takeWhile (·.id != keep)
  for step in steps do
    if failing || step.onSuccess then close step.site step

def fallsThrough : Read Bool := do
  return match (← get).program.commands.back? with
    | some (_, .finish _) | some (_, .goto _) | some (_, .effect "fault" ..) | some (_, .effect "tail" ..) => false
    | _ => true

private def exit (site : Site) (ok : Bool) (last : Option String := none) : Read Unit := do
  let ctx ← read
  let clears := if ok then ctx.clearSuccess else ctx.clearFailure
  for n in clears do effect site "clear" [n]
  if let some tag := last then mark site tag
  append site (.finish ok)

def finish (site : Site) (ok : Bool) (last : Option String := none) : Read Unit := do
  closeTo 0 (!ok)
  exit site ok last

private def resume (site : Site) : Option String → Read Unit
  | some t => goto site t
  | none => exit site false

def Rescue.restore (r : Rescue) (site : Site) : Read Unit := do
  for step in r.closing do close site step
  resume site r.target

def decline (site : Site) : Read Unit := do (← get).scope.rescue.restore site

def endBody (site : Site) : Read Unit := do
  if (← read).source.body.logical.isSome && (← fallsThrough) then finish site true
  for (group,tail) in (← get).pending do
    for (target,step) in group do
      mark step.site target
      close step.site step
    resume site tail
  if (← get).propagated then
    mark site "(ordinary refusal)"
    exit site false

def Environment.inside (s : Environment) : Environment :=
  {s with scope := {s.scope with inner := true}}

def nested (action : Read α) : Read α := do
  let outer := (← get).scope
  modify Environment.inside
  let a ← action
  modify fun s => {s with scope := outer}
  return a

def scopedBody (body : Read Unit) : Read Unit := nested do
  let keep := markOf (← get).scope.closing
  body
  if ← fallsThrough then closeTo keep

def resolveTarget (ctx : Context) (spelling : String) : String := Id.run do
  if ctx.localCalls.contains spelling then return spelling
  let named := ctx.calls.nominals.call spelling
  if let some target := ctx.calls.localTarget? named then return target
  if let some member := ctx.calls.memberTarget? named then return member
  if let some l := ctx.source.body.logical then
    let stem := (named.splitOn "<").head!
    if !(stem.startsWith l.qualifier) && ctx.calls.lexical (l.qualifier ++ stem) then
      return l.qualifier ++ named
  return ((ctx.calls.prefixTarget ctx.source.environment.shapes ctx.source.signature named).toOption.map Prod.fst).getD named

def syntaxContext : Read SyntaxContext := do
  let c ← read
  let s ← get
  let values := c.source.body.members.valueNames? c.source.environment.shapes c.calls c.source.body.logical
  let values := c.source.environment.shapes.withSelections c.calls values s.types s.scope.names.bindings s.scope.fieldNames
  return ⟨values,c.origin, c.source.body.logical.isSome, s.implicitPlaces.insertMany s.scope.declared,
    s.scope.fieldNames, c.source.body.logical, c.source.environment.shapes.scalarEndpoint? c.calls,
    fun n => (c.calls.lookup (resolveTarget c n)).toOption.join,
    c.calls.bufferWindows c.source.environment.shapes
      (fun n => c.source.environment.shapes.placeType? s.types (s.scope.names.place n))⟩

theorem forwarded_iff : forwarded xs fields spelling = .ok actual ↔ Forward spelling xs fields actual := by
  let s : Surface.Frame.State := {cursor := {path := "", tokens := #[]}, signature := default, file := none}
  constructor
  · intro h
    unfold forwarded at h
    obtain ⟨⟨a, t⟩, read, eq⟩ := Core.Result.bind_ok h
    cases eq
    have run : Surface.Frame.forwardPlaces default xs fields spelling s = .ok actual t := by
      unfold Surface.Pass.finish at read
      split at read <;> try contradiction
      cases read
      assumption
    exact (forwardPlaces_iff.mp run).1
  · intro h
    have run : Surface.Frame.forwardPlaces default xs fields spelling s = .ok actual s :=
      forwardPlaces_iff.mpr ⟨h, rfl⟩
    simp only [forwarded, Surface.Pass.finish]
    rw [run]
    rfl

end Vive.Compiler.Correspondence.Framed
