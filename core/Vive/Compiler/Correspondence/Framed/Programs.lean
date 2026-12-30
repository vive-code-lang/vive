-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Core.FieldProjection
import Vive.Core.KeyLower.Symbols
import Vive.Surface.Frame.Parser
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
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.OperandHints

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
  | position (place : String)

def Command.instruction : Command → Source.Instruction
  | .label name | .position name => .text [name ++ ":"]
  | .goto name => .text ["jump", name]
  | .effect "read.place" (dst :: src :: fields) edge =>
    .text (Core.FieldProjection.words dst src fields ++ edge.words)
  | .effect "borrow.place" (dst :: src :: fields) edge =>
    .text (Core.FieldProjection.words dst src fields (borrow := true) ++ edge.words)
  | .effect operator args edge => Source.Instruction.ofWords (operator :: args ++ edge.words)
  | .finish ok => .text ["return", if ok then "ok" else "err"]

/-- Keep command spans relative while reading an out-of-line handler. -/
structure CommandRows extends Surface.Frame.OperandSpans where
  commands : Array (Site × Command) := #[]

def CommandRows.append (p part : CommandRows) : CommandRows :=
  ⟨p.toOperandSpans.appendAt part.toOperandSpans p.commands.size, p.commands ++ part.commands⟩

/-- A job can reuse an earlier opening while preparing its own cut. -/
structure WorkerProjection where
  scope : PlaceScope
  term : Surface.Expr
  input : NamedInput

structure Program extends CommandRows where
  origin : FrameOrigin := .authored
  scopePath : List Nat := []
  editors : Array EditCall.Plan := #[]
  pairs : Array PairCall.Plan := #[]
  repeats : Array Repeat.Plan := #[]
  ranges : Array RangeSite := #[]
  exits : Array ReturnSite := #[]
  calls : Array InvocationPlan := #[]
  views : Array Indexed.Views.Query := #[]
  workerProjections : Array WorkerProjection := #[]
  fieldReads : Array Indexed.Fields.Query := #[]
  residentReads : Array Indexed.Residents.Query := #[]
  lookups : Array Indexed.Cells.Query := #[]
  stores : Array Indexed.Store := #[]
  windows : Array Windows.Plan := #[]
  conditions : Array Condition.Site := #[]
  members : Array Collection.Site := #[]
  locals : Array (String × String) := #[]
  discardedWord? : Option String := none

def Program.lines (p : Program) (file : String) : Array Source.Line :=
  p.commands.map fun (site, c) => ⟨site.line, c.instruction, some file, site.column⟩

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
  privateStem : {stem : String // stem = privatePrefix (spellings source)}
  localCalls : Std.HashMap String Surface.Frame.LocalCall

abbrev Context.arithmetic (c : Context) := c.source.body.logical.arithmetic

structure Scope where
  observations : Std.HashMap String Surface.Frame.Observation := {}
  inner : Bool := false
  names : Names := {}
  declared : Std.HashSet String := {}
  closing : List Close := []
  openings : Surface.Frame.Openings := {}
  rescue : Rescue := {}
  retry : Option Rescue := none
  loop : Option (String × String × Nat) := none
  fieldNames : Surface.NamedPlaces := {}

structure Environment where
  delayed : List (Surface.Frame.Delayed (Scope × Context)) := []
  wordTemps : Array String := #[]
  scope : Scope := {}
  blockValue? : Option Surface.Frame.BlockValue := none
  editor? : Option Surface.Frame.EditTarget := none
  newlyDeclared : List String := []
  pastLabel : Bool := false
  types : Std.HashMap String String := {}
  labelCount : Nat := 0
  propagated : Bool := false
  handlers : Array CommandRows := #[]
  faults : Array (Site × String × List Close) := #[]
  lastClose : Nat := 0
  routes : Std.HashMap (Nat × Option String) String := {}
  pending : Array (Array (String × Close) × Option String) := #[]
  uses : Requests := {}
  capturePass : Surface.Frame.CapturePass := .body
  workers : Array (String × Program) := #[]
  generated : Surface.Frame.WorkerNames := {}
  helperCount : Nat := 0
  nextChild : Nat := 0
  program : Program := {}
  choiceLenders? : Option Surface.Frame.ChoiceLenders := none
  /-- Producer types seen while tracing lenders in one lexical scope. -/
  lenderTypes? : Option (List (Surface.Expr × String)) := none

abbrev Read := ReaderT Context (StateT Environment (Except String))

def initial (source : Frame.Source) (origin : String) : Context × Environment := Id.run do
  let (calls,shapes) := source.environment.calls.enter source.declaration.procedure.get!.name source.environment.shapes
  let source := {source with environment := {source.environment with shapes}}
  let source := if !source.signature.protectedSlots.isEmpty then source.operandNames else source
  let calls := calls.bindFrames source.declaration.procedure.get!.frame.entry
  let sig := source.signature
  let declared := sig.formals
  let types := sig.withTypes fun typeOf =>
    Std.HashMap.ofList (declared.filterMap fun f => (typeOf f).map fun ty => (f.name, source.types.resolve ty))
  let scalar := fun x => source.environment.shapes.isScalar (types.getD x "")
  let clearSuccess := source.body.logical.clearSuccess.filter scalar
  let clearFailure := source.body.logical.clearFailure.filter scalar
  let scope : Scope := {declared := Std.HashSet.ofList (declared.map (·.name))}
  let scope := SourceSlots.protectedNames.foldl (fun (scope : Scope) (n,key) =>
    if !scope.declared.contains key then scope else
    {scope with declared := (scope.declared.erase key).insert n
                names.bindings := scope.names.bindings.insert n key}) scope
  -- The written header introduces only individual vacancies as new destinations.
  let newlyDeclared := declared.filterMap fun f => if f.live || f.brand.isSome then none else some f.name
  return (⟨source, origin, calls, clearSuccess, clearFailure, ⟨_,rfl⟩, {}⟩,
          {types, scope, newlyDeclared})

/-- The checked signature may already have expanded its named groups. -/
def Context.writtenEntry (ctx : Context) :=
  ctx.source.declaration.procedure.elim [] (·.frame.entry)

@[inline] def Context.workerName (ctx : Context) (kind : Surface.Frame.WorkerKind) (suffix : String)
    (moduleKey? : Option String := none) :=
  Surface.Frame.workerName ctx.calls ctx.source.declaration.procedure.get!.name kind suffix moduleKey?

/-- Repeated uses of a path or ambient operation name one worker.
    The ordinal is shared with later local function declarations. -/
def intern (kind : Surface.Frame.WorkerKind) (suffix : String) (identity := suffix)
    (shared := kind == .exchange) : Read (Surface.Frame.WorkerName × Bool) := do
  let key := (kind,identity)
  if let some w := (← get).generated[key]? then return (w,false)
  let ctx ← read
  let w := ctx.workerName kind suffix (if shared then some identity else none)
  modify fun s => {s with generated := s.generated.insert key w, helperCount := s.helperCount+1}
  return (w,true)

def request (place : String) (mode : Surface.Frame.CallMode) (exiting := false) : Read Unit := do
  let s ← get
  if s.uses.outer.isEmpty then return
  let place := mode.capturePlace place
  if s.uses.outer.contains place then
    let editor? := if mode == .take && !exiting then s.editor?.map (·.take place) else s.editor?
    set {s with editor?,uses := s.uses.add place mode}

def Context.requestCall (ctx : Context) (c : Surface.Frame.Callable) (skip : Nat) (args : List String)
    (name : String → String := id) : Read Unit := do
  for (n,m) in ← liftM (c.captureArguments ctx.calls ctx.source.declaration.header.file (← get).uses.outer skip args) do
    request (name n) m

private def mention (place : String) : Read Unit := do
  unless (← get).uses.outer.isEmpty do
    request (place.takeWhile fun c => c != '.' && c != '[') .read

def name (place : String) : Read String := do
  let n := (← get).scope.names.place place
  mention n
  return n

def observation (arg : Surface.Expr) : Read Surface.Frame.Observation := do
  let .name n := arg | throw "expected a named task observation"
  let scope := (← get).scope
  let some task := scope.observations[scope.names.place n.text]? | throw s!"unknown observation {n.text}"
  return task

def Environment.hasPlace (s : Environment) (key : String) : Bool :=
  s.scope.declared.contains key

/-- A physical root may have a different type from a local shadow.
    Only source spellings need lexical resolution. -/
def typeOf (place : String) : Read (Option String) := do
  return (← read).source.environment.shapes.placeType? (← get).types place

/-- A resolved destination supplies its own type before a contextual hint. -/
@[inline] def receivingType (dst hint : Option String) : Read (Option String) := do
  return (← dst.bindM typeOf) <|> hint

def nameType (key : String) : Read (Option String) := do
  let ty ← typeOf (← name key)
  let st ← get
  let shapes := (← read).source.environment.shapes
  return ty <|> shapes.indexedAliasType? st.scope.fieldNames key

def slot (place ty : String) : Read String := do
  let ty := Surface.Frame.TypeNames.storageName (← read).calls.parameters ty
  modify fun st =>
    {st with program := {st.program with locals := st.program.locals.push (place, ty)},
             types := st.types.insert place ty, newlyDeclared := place :: st.newlyDeclared}
  return place

def temporary (ty : String := "word") : Read String := do
  let state ← get
  slot ((← read).privateStem.val ++ toString state.program.locals.size) ty

def nameLocal (key place : String) : Read Unit := do
  if key == "_" then return
  modify fun e =>
    let bound := e.scope.names.bindings.insert key place
    {e with scope := {e.scope with names := {e.scope.names with bindings := bound},
                                   declared := e.scope.declared.insert key,
                                   fieldNames := e.scope.fieldNames.erase key}}

/-- Fix the physical path for both expression reads and forwarded operands. -/
def Scope.bindPlace (s : Scope) (key : String) (target : Surface.NamedPlace) : Scope :=
  let fixed := target.inputs.foldl (fun names n => names.insert ("#" ++ n) n) s.names.bindings
  let bindings := fixed.insert key target.spelling
  {s with names := {s.names with bindings}, declared := s.declared.insert key,
          fieldNames := s.fieldNames.insert key target}

def localStorage (key ty : String) : Read String := do
  let env ← get
  -- An inferred field or result can have a spelling absent from the source tokens.
  let ctx ← read
  let label := SourceSlots.operandName key
  let privateName := key == "_" || key.startsWith ctx.privateStem.val || Surface.Frame.privateName key || ctx.calls.parameters.contains key
  if env.scope.inner || env.types.contains label || privateName then temporary ty else slot label ty

def introduce (key ty : String) : Read String := do
  let place ← localStorage key ty
  nameLocal key place
  return place

def writablePlace (key : String) : Read String := do
  let dst ← name key
  let root := dst.takeWhile (· != '.')
  unless (← get).hasPlace key || (← get).types.contains root do throw s!"unknown place '{key}'"
  request root .edit
  return dst

def outputPlace (key ty : String) : Read String := do
  if (← get).hasPlace key || key.contains '.' then writablePlace key
  else introduce key ty

@[inline] private def nextLabel : Read Nat := do
  let n := (← get).labelCount
  modify fun s => {s with labelCount := n + 1}
  return n

def label : Read String := do return s!"(edge {← nextLabel})"

/-- An observation or implicit success edge. -/
def newPosition : Read String := do return s!"(position {← nextLabel})"

def append (site : Site) (command : Command) : Read Unit :=
  modify fun s => {s with
    newlyDeclared := if command matches .label _ | .position _ then s.newlyDeclared else []
    program := {s.program with commands := s.program.commands.push (site, command)}}

def mark (s : Site) (l : String) := append s (.label l)
def goto (s : Site) (l : String) := append s (.goto l)

/-- Reuse a position when consecutive operands emit no actions. -/
def checkpoint (site : Site) : Read String := do
  match (← get).program.commands.back? with
  | some (_, .label name) | some (_, .position name) => return name
  | _ =>
    let tag ← newPosition
    append site (.position tag)
    return tag

def Scope.enter (s : Scope) (step : Close) : Scope :=
  {s with closing := step :: s.closing, rescue := s.rescue.enter step, retry := s.retry.map (·.enter step)}

def register (site : Site) (words : List String) (onSuccess := true) : Read Unit :=
  modify fun s =>
    let id := s.lastClose + 1
    {s with lastClose := id, scope := s.scope.enter ⟨id,words,onSuccess,site⟩}

def retainLenders (enclosing : Scope) (held : List Surface.Frame.Close) : Read Unit := do
  modify fun s => {s with scope.closing := enclosing.closing, scope.rescue := enclosing.rescue,
                          scope.retry := enclosing.retry}
  for step in held.reverse do register step.site step.words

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

/-- The current rescue also protects computed inputs. Older scope
    actions remain active past its refusal target. -/
private def Scope.active (scope : Scope) : List Close :=
  match scope.rescue.closing.getLast? with
  | none => scope.closing
  | some last => scope.rescue.closing ++ (scope.closing.dropWhile fun c => c.id >= last.id)

/-- A checked integer action under [trap] unwinds to its own fault.
    Evaluating its operands still uses the enclosing refusal handler. -/
def numericChecks (site : Site) (checked : Bool) (action : Read α) : Read α := do
  unless checked && (← read).arithmetic.word == .trap do return ← action
  let outer := (← get).scope.rescue
  let target ← label
  modify fun s => {s with scope.rescue := ⟨some target, []⟩,
                          faults := s.faults.push (site,target,s.scope.active)}
  let result ← action
  modify fun s => {s with scope.rescue := outer}
  return result

/-- Free operands identify the enclosing places visible to a local
    function. Its direct calls also request all transitively captured
    inputs in the modes of their originating closure. -/
private def captureModes (op : String) (args : List String) : Read Unit := do
  let callees := Source.Targets.indices (op :: args)
  for (arg, i) in args.zipIdx do
    unless callees.contains (i+1) || Source.operandRole (op :: args) (i+1) != .place do mention arg
  let target :: actuals := args | return
  unless Source.Call.direct op do
    for (n,mode) in Surface.Frame.CallMode.updates op target actuals do request n mode
    return
  let ctx ← read
  if let some sig := ctx.calls.find? (Source.Targets.name target) then
    let row := (Source.Call.parse actuals).operands.getD []
    ctx.requestCall sig 0 row
  if let some worker := ctx.localCalls[target]? then
    for (n, mode) in worker.actuals do request n mode

private def liftedOperands (ctx : Context) (op : String) (args : List String) : List String := Id.run do
  unless !ctx.localCalls.isEmpty && Source.Call.direct op do return args
  let target :: actuals := args | return args
  let some worker := ctx.localCalls[target]? | return args
  let binding := Source.Call.parse actuals
  let ps := binding.operands.getD [] ++ worker.actuals.map Prod.fst
  return worker.target :: {binding with operands := some ps}.words

private def recordEffect (site : Site) (op : String) (operands : List String) (edge : Continuation) (closing : Bool) : Read Unit := do
  let route ← match edge with
    | .propagate => do pure (Continuation.otherwise (← failure))
    | other => pure other
  unless (← get).uses.outer.isEmpty do captureModes op operands
  let ctx ← read
  let cmd := Command.effect op (liftedOperands ctx op operands) route
  let st ← get
  let scope := st.scope
  unless closing || scope.openings.isEmpty do
    if let some why := Surface.Frame.reservation? ctx.calls scope.openings cmd.instruction then throw why
  if !(scope.closing.isEmpty && scope.rescue.closing.isEmpty) && Source.Targets.unwindSite cmd.instruction then
    let owned := fun n => ((st.types[n]?.bind ctx.calls.storageType?).map Core.Ty.owns).getD true
    -- The live fields of each open owner share its release scope.
    let closing := scope.active
    let edits := closing.filterMap fun c =>
      match c.words with
      | "pack" :: n :: parts | "inject" :: n :: _ :: parts =>
        if c.onSuccess then some (n,parts) else none
      | _ => none
    -- Anchor an unregistered edit to its original home. Only the
    -- complete physical frame determines its descending position.
    let fallback : List (Option String × List String) := Id.run do
      if edits.isEmpty then return []
      let drops := closing.filterMap fun c => match c.words with | ["drop",n] => some n | _ => none
      let covered := Std.HashSet.ofList (drops ++ edits.flatMap Prod.snd)
      return edits.reverse.filterMap fun (n,_) => if covered.contains n then none else some (some n,[n])
    let groups := closing.foldr (init := fallback) fun c groups =>
      match c.words with
      | ["drop",n] => if owned n then (none,[n]) :: groups else groups
      | "pack" :: n :: parts | "inject" :: n :: _ :: parts =>
        if !c.onSuccess then groups else
          let aliases := Thunk.mk fun _ =>
            let fields := st.types[n]?.bind fun t => (ctx.source.environment.shapes.fields t none).toOption
            Std.HashMap.ofList ((fields.getD []).map (fun f => n ++ "." ++ f.1) |>.zip parts)
          groups.map fun (root,xs) => (root,xs.flatMap fun home =>
            if home == n then parts.reverse.filter owned
            else if home.startsWith (n ++ ".") then [Surface.Frame.placePath {} aliases.get home]
            else [home])
      | _ => groups
    let groups := groups.map fun
      | (_,[]) => []
      | (some root,xs) => ["{",root,"="] ++ xs ++ ["}"]
      | (none,xs) => if xs.length > 1 then "{" :: xs ++ ["}"] else xs
    let drops := groups.flatten
    -- A jump can bring later physical owners into the descending order.
    let resident := fun n => !st.newlyDeclared.contains n && owned n
    let fixed := if st.uses.outer.isEmpty then ctx.writtenEntry.reverse.takeWhile (· matches .slot _) else []
    let args := fixed.filterMap fun | .slot f => some f.name | _ => none
    if !drops.isEmpty && (st.pastLabel || groups.any (·.length > 1) ||
        !drops.isPrefixOf ((st.program.locals.toList.reverse.map Prod.fst).filter resident ++ args.filter owned)) then
      append site (.effect "unwind" drops .next)
  append site cmd

def effect (site : Site) (op : String) (operands : List String) (edge : Continuation := .next) : Read Unit :=
  recordEffect site op operands edge false

def close (site : Site) (step : Close) : Read Unit :=
  recordEffect site step.words.head! step.words.tail .next true

def stageOperands (build : Read α) (arm := false) : Read α := do
  let enclosing := (← get).scope
  let since := (← get).lastClose
  let operands ← build
  let st ← get
  if markOf st.scope.closing > since then
    let (held,done) := Surface.Frame.stagedLenders st.scope.closing since arm st.choiceLenders?
    for step in done do close step.site step
    retainLenders enclosing held
  return operands

def closeTo (keep : Nat) (failing := false) : Read Unit := do
  let steps := (← get).scope.closing.takeWhile (·.id != keep)
  for step in steps do
    if failing || step.onSuccess then close step.site step

def fallsThrough : Read Bool := do
  return match (← get).program.commands.back? with
    | some (_, .finish _) | some (_, .goto _) | some (_, .effect "fault" ..) | some (_, .effect "tail" ..)
    | some (_, .effect "return" ..) => false
    | _ => true

private def exit (site : Site) (ok : Bool) (last : Option String := none) : Read Unit := do
  let ctx ← read
  let mut clears := if ok then ctx.clearSuccess else ctx.clearFailure
  unless clears.isEmpty do
    -- A fresh operand position cannot be a jump target.
    let rows := (← get).program.commands
    let prior := if rows.back? matches some (_, .position _) then rows[rows.size - 2]? else rows.back?
    if let some (_, .effect "move" [src, _] .next) := prior then
      clears := clears.erase src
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
  if ← fallsThrough then finish site true
  for part in (← get).handlers do
    modify fun s => {s with program.toCommandRows := s.program.toCommandRows.append part}
  for (group,tail) in (← get).pending do
    for (target,step) in group do
      mark step.site target
      close step.site step
    resume site tail
  if (← get).propagated then
    mark site "(ordinary refusal)"
    exit site false
  let outer := (← get).scope
  for (at_, target, pending) in (← get).faults do
    mark at_ target
    modify fun s => {s with scope.closing := pending,scope.rescue.closing := []}
    effect at_ "fault" []
  modify fun s => {s with scope := outer}

def Environment.inside (s : Environment) : Environment :=
  {s with scope := {s.scope with inner := true}}

def Environment.resumeEditor (s : Environment) (outer : Option Surface.Frame.EditTarget) :=
  Surface.Frame.EditTarget.afterScope outer s.editor? fun place => match s.program.commands.back? with
    | some (_, .effect "return" (dst :: _) _) => dst == place
    | _ => false

def nested (action : Read α) : Read α := do
  let outer := (← get).scope
  let editor? := (← get).editor?
  modify Environment.inside
  let a ← action
  modify fun s => {s with scope := outer, editor? := s.resumeEditor editor?}
  return a

def scopedBody (body : Read Unit) : Read Unit := nested do
  let keep := markOf (← get).scope.closing
  body
  if ← fallsThrough then closeTo keep

def resolveTarget (ctx : Context) (spelling : String) : Except String String :=
  ctx.calls.resolveTarget ctx.source.body.logical.qualifier spelling (Surface.Frame.declaresLocal ctx.localCalls spelling)

def Context.targetAt (ctx : Context) (t : Surface.Token) : Except String String :=
  ctx.calls.targetAt ctx.source.body.logical.qualifier t (Surface.Frame.declaresLocal ctx.localCalls t.text)

def PlaceScope.inputViews (p : PlaceScope) (ctx : Context) : Surface.Frame.Callables.InputViews :=
  ⟨ctx.calls,p.shapes,(fun n => p.shapes.placeType? p.types (p.names.place n)),!p.names.projections.isEmpty⟩

def inputViews (ctx : Context) (s : Environment) :=
  PlaceScope.inputViews ⟨s.scope.names,s.types,ctx.source.environment.shapes⟩ ctx

private def PlaceScope.syntaxFor (scope : PlaceScope) (c : Context) (places : Std.HashSet String)
    (aliases : Surface.NamedPlaces) : SyntaxContext :=
  let codes := c.source.environment.codes
  let views := scope.inputViews c
  let values := c.calls.valueNames? scope.shapes c.source.body.logical.qualifier (Surface.Frame.declaresLocal c.localCalls)
  let values := scope.shapes.selectionNames values (views.operandEvidence aliases)
  ⟨values,c.origin,places,aliases,c.source.body.logical,scope.shapes.scalarEndpoint? c.calls,
    fun t => ((c.targetAt t).bind c.calls.lookup).toOption.join, views, none,
    c.calls.typeName? (Surface.Frame.Dimension.declared codes),codes⟩

@[inline] def PlaceScope.operandContext (scope : PlaceScope) (ctx : Context) (places : Std.HashSet String)
    (aliases : Surface.NamedPlaces) : Surface.Frame.OperandContext Read :=
  let declared := (scope.inputViews ctx).operandEvidence aliases
  let role := fun label =>
    let caller := scope.syntaxFor ctx places aliases
    ctx.calls.forwardedOperand? (Phrase.cursor caller []) caller.codes caller.exits.inputGroups label
  let capture : Read (Read (Option Surface.Frame.TypeNet.Producer) → Option Surface.Frame.TypeNet.Producer) := do
    let state ← get
    return fun probe => ((probe.run ctx).run state).toOption.bind Prod.fst
  ⟨ctx.calls,scope.shapes,ctx.source.body.logical.inputGroups,declared,role,
    (fun t => liftM (ctx.targetAt t)),(fun _ _ query => query),capture,none⟩

@[inline] def operandContext (ctx : Context) (s : Environment) :=
  PlaceScope.operandContext ⟨s.scope.names,s.types,ctx.source.environment.shapes⟩ ctx s.scope.declared s.scope.fieldNames

def syntaxContext : Read SyntaxContext := do
  let c ← read
  let s ← get
  return PlaceScope.syntaxFor ⟨s.scope.names,s.types,c.source.environment.shapes⟩ c s.scope.declared s.scope.fieldNames

end Vive.Compiler.Correspondence.Framed
