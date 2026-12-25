-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Windows
import Vive.Surface.Frame.OperationSyntax
import Vive.Surface.Frame.Closure.Environment

namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (Callable)
open Source.Targets (HandlerKind)
open Core.Check (Continuation)

def routed (site : Site) (suffix : Suffix) (act : Continuation → Read Unit) : Read Unit := do
  match suffix with
  | .edge route => act route
  | .either =>
    let join ← label
    act (.target join)
    mark site join
  | .retry =>
    let some target := (← get).scope.retry | throw "retry outside a retry block"
    act (.otherwise (← target.route))

abbrev Written (op : Operation) := {r : Windows.Rows // op.windows? = some r.written}

structure Actuals (op : Operation) where
  symbol : String
  supplied : List String
  places : List String
  windows? : Option (Written op)

def Operation.supplied (op : Operation) (formals : List String) : Read (List String × Option (Written op)) := do
  match h : op.windows? with
  | some xs =>
    let rows ← Windows.arguments xs formals
    return (rows.val.actual.map Windows.Row.text, some ⟨rows.val,by rw [rows.property.1]; exact h⟩)
  | none => pure ()
  return (← liftM (forwarded op.operands formals id),none)

private def boundCut (args : List α) (place : α → Option String) (replace : α → String → α)
    (target? : Option Callable := none) : Read (Option (List α)) := do
  let c ← read
  let env ← get
  let some (row,bindings) ← liftM <| Surface.Frame.Closure.boundCut c.calls c.source.declaration.header.file
    env.uses.outer env.scope.names.bindings args place replace target? | return none
  modify fun s => {s with scope.names.bindings := bindings}
  return some row

private def boundPlaces (row : List String) (target? : Option Callable := none) : Read (List String) := do
  let some places ← boundCut row some (fun _ n => n) target? | return row
  for key in places do
    if key.startsWith Surface.Frame.Closure.memberPrefix then discard <| name key
  return places

private def preparePlaces (site : Site) (target : String) (signature : Option Callable) (args : List String)
    (store : Option (HandlerKind × String) := none) : Read (List String × List String) := do
  let some callee := signature | return ([],args)
  let skip := store.elim 0 (·.1.roles)
  let layout := callee.layout.atCut (← read).calls skip args
  let callee := layout.callee
  let fields := callee.argumentFields skip
  let values ← callee.widenInputs (← read).calls (← read).source.environment.shapes fields args nameType fun x ty d => do
    promoteInteger site (← name x) ty d
  let captured? := Surface.Frame.LocalCall.lender? (← read).localCalls target
  freshResults site layout values store (literals := true) (captured? := captured?)

private def callPlaces (site : Site) (target : String) (signature : Option Callable) (args : List String)
    (writes : List (Option Surface.Token)) : Read (List String × List String) := do
  let args ← boundPlaces args signature
  let (inferred,values) ← preparePlaces site target signature args
  let names := (← get).scope.names
  let places := values.map fun word => match Surface.Frame.windowParts? word with
    | some (parent,coords) => names.place parent ++ "[" ++ ",".intercalate coords ++ "]"
    | none => names.argument word
  let row ← Surface.Frame.writebackWords (fun t => outputPlace t.text "word") places writes
  return (inferred,row)

def actuals (site : Site) (op : Operation) (target : String) : Read (Actuals op) := do
  let c ← read
  let signature := (← liftM (c.calls.lookup target)).map (·.writtenFrame op.operands)
  let names := signature.elim [] fun f => f.frameOperands (·.name)
  let (args,windows) ← op.supplied names
  let (inferred,places) ← callPlaces site target signature args op.writebacks
  return ⟨Callable.completeTarget inferred target,args,places,windows⟩

/-- Both exits publish their selected slots directly, including live
    takes that the handler returns to the caller. -/
private def Callee.issueCall (callee : Callee) (site : Site) (args : Arguments) (frame : CallFrame)
    (edge : Continuation) (kind := "call") (complete := false) (writes : List (Option Surface.Token) := []) : Read Unit := do
  let ctx ← read
  let places ← if complete then do
    Surface.Frame.writebackWords (fun t => outputPlace t.text "word") frame.row writes
  else pure (frame.signature.frame.formals.map frame.slot)
  let first ← checkpoint site
  effect site kind (frame.signature.applied callee.target.text :: Source.Call.given places) edge
  let last ← checkpoint site
  let direct (fs : List Source.Formal) (position : String) :=
    let actions := fs.map fun f =>
      let place := frame.slot f
      Issue.send ⟨f.name,place,place⟩
    CallOutputs.mk actions (some position) position
  let (accepted,refused?) := match edge with
    | .branch yes no => (yes,some no)
    | _ => (last,none)
  let results := direct callee.signature.successResults accepted
  let results ← if writes.isEmpty then pure results else do
    let names := (← get).scope.names
    let staged := (frame.signature.frame.entry.zip writes).filterMap fun (field,t?) =>
      match field,t? with
      | .slot f, some t =>
        let dst := names.argument t.text
        some (Issue.send ⟨f.name,dst,dst⟩)
      | _,_ => none
    pure {results with first? := none, actions := results.actions ++ staged}
  let failure? := refused?.map (direct callee.signature.failureResults)
  let c := callee.signature
  let symbol := frame.signature.applied (callee.symbol ctx)
  -- Result and grant positions refer to the expanded physical frame.
  let sig ← if Frontend.Layouts.grouped c.frame then do
      let frames ← liftM ctx.source.layouts.index.get
      let (p,_) ← liftM (Frontend.Layouts.groups frames (c.origin.file.getD "") ⟨symbol,c.frame,false⟩)
      pure p.frame
    else pure c.frame
  let plan := InvocationPlan.mk callee.written symbol (callee.workerSignature ctx sig)
    args results failure? first last
  modify fun s => {s with program := {s.program with calls := s.program.calls.push plan}}

def Callee.directCall (callee : Callee) (site : Site) (args : Arguments) (frame : CallFrame)
    (edge : Continuation) (kind := "call") (complete := false) (writes : List (Option Surface.Token) := []) : Read Unit := do
  if complete then return ← callee.issueCall site args frame edge kind complete writes
  let (bound,frame) ← frame.openPositions site args
  let enter := fun route => callee.issueCall site bound.val frame route kind
  if frame.repack.isEmpty then return ← enter edge
  let steps := frame.repack ++ (← get).scope.rescue.closing
  {bound.val with onRefusal := some steps}.dispatch site edge enter

def issueFrame (callee : Callee) (site : Surface.Site) (given : List Input) (edge : Core.Check.Continuation)
    (outputs? : Option Bindings := none) (kind := "call") (writes : List (Option Surface.Token) := []) : Read Unit := do
  let separate := !(edge matches .propagate) || !callee.signature.retainsOnRefusal
  let results := callee.signature.vacantHints (outputs?.getD []) nameType
  let args ← callee.evaluate given (results := results) (separate := separate) (complete := outputs?.isSome)
  let row := args.val.inputs.map fun x => (x.formal,x.bounds?.getD x.slot)
  let frame ← match outputs? with
    | none => do
      let frame ← CallFrame.prepare site callee args.val.row none none []
      pure {frame with inputs := .ofList row}
    | some outputs => CallFrame.physical site callee row outputs
  let success? := if outputs?.isNone && !callee.signature.logical && args.val.owners.any (!·.onSuccess) then
      some (do releaseInputs (← frame.remaining args.val true))
    else none
  args.val.dispatch site edge (callee.directCall site args.val frame · kind outputs?.isSome writes) success?

def Callee.inputAt (c : Callee) (env : Environment) (site : Site) (f : Source.Formal)
    (arg : Surface.Frame.CallOperand) :=
  let e := c.signature.frameInput c.caller.views site f {value:=arg,mode?:=none}
  -- A bare physical place lends its storage, including writeback.
  let e := match c.signature.mode f, e with
    | .frame, .name n =>
      let held := fun key => env.hasPlace key || env.scope.names.bindings.contains key
      if held n.text || (n.text.contains '.' && held (n.text.takeWhile (· != '.'))) then .unary (site.token "edit") e else e
    | _, _ => e
  (term e).callInput

def Operation.invoke (site : Site) (op : Operation) (target : String) (edge : Continuation) : Read Unit := do
  let args ← actuals site op target
  let c ← read
  let kind ← liftM (op.policy.opcode c.calls (some c.origin)
    (if op.operands.contains ".." then args.supplied else op.operands))
  let command := effect site kind (args.symbol :: Source.Call.given args.places) edge
  let some rows := args.windows? | return ← command
  let names := (← get).scope.names
  let first ← checkpoint site
  command
  let last ← checkpoint site
  let plan := Windows.Plan.mk op target names rows.val rows.property first last
  modify fun s => {s with program := {s.program with windows := s.program.windows.push plan}}

private def parts (site : Site) (op : String) (args : List String) (range? : Option RangeScope) : Read (List String) := do
  if let some (shape,dsts,src) := Vive.Surface.Frame.ResultShape.operands? op args id then
    let c ← read
    if let some types := shape.types? c.calls c.source.environment.shapes (← nameType src) (← get).scope.names.place then
      for (dst,ty) in dsts.zip types do
        if (← needsPlace dst) then
          let ty := (c.source.defaults.hint? c.calls.nominals dst).getD ty
          let place ← introduce dst ty
          if shape matches .item then beginResult site place ty
    return args
  if op != "pack" && op != "unpack" then return args
  let root :: actual := args | return args
  if op == "unpack" then request (← name root) .take
  let some ty ← nameType root | return args
  let source := (← read).source
  let some fields := (source.environment.shapes.fields ty).toOption | return args
  let expanded ← liftM (forwarded actual (rangeFields range? (fields.map Prod.fst)) id)
  unless op == "unpack" && expanded.length == fields.length do return root :: expanded
  let places ← (expanded.zip fields).mapM fun (n, (_, field)) => do
    if n == "_" then return ← temporary field
    if ← needsPlace n then discard <| introduce n field
    return n
  return root :: places

/-- Resolve nominal types and call targets in the declaring scope.
    Only place operands follow the local value names. -/
def arguments (ctx : Context) (env : Names) (op : String) (args : List String) :=
  let args := (ctx.calls.nominals.typeOperands? op args).getD args
  let callees := Source.Targets.indices (op :: args)
  args.zipIdx.mapM fun (n, i) =>
    if callees.contains (i+1) then resolveTarget ctx n
    else if Source.operandRole (op :: args) (i+1) != .place then pure n
    else pure (env.argument n)

def Operation.invokes (op : Operation) := !(op.policy matches .primitive)

private def handlerArgs (kind : HandlerKind) (site : Site) (range? : Option RangeScope)
    (signature : Option Callable) (target store : String) (written : List String) : Read (EditCall.Extra range? written) := do
  if signature.isNone && written.contains ".." then throw s!"unknown signature for {target}"
  let n := kind.extraBounds
  let places := EditCall.places written
  let calls := (← read).calls
  let positions := (places.take n).map (fun x => (x,[])) ++ signature.elim [] (fun t =>
    calls.handlerFields t kind.roles (places.drop n) (fun f => (Surface.Frame.frameKey f,[])) fun name members =>
      (name,members.map Surface.Frame.frameKey))
  let fields := positions.map Prod.fst
  let defaults := signature.elim {} (·.handlerDefaults)
  match h : forwarded places (EditCall.operands range? fields defaults) id with
  | .error why => throw why
  | .ok actual =>
    let row ← boundPlaces (actual.drop n)
    let (inferred,values) ← preparePlaces site target signature row (some (kind,store))
    unless (← get).uses.outer.isEmpty do
      let names := (← get).scope.names
      request (names.argument store) .edit
      if let some sig := signature then
        let ctx ← read
        ctx.requestCall sig kind.roles values names.argument
    return ⟨positions,defaults,actual,actual.take n ++ values,forwarded_iff.mp h,inferred⟩

/-- Literal and substituted handlers can belong to different files on one line. -/
def Operation.handler (op : Operation) (c : Context) (name : String) : Except String String :=
  match op.first? with
  | none => resolveTarget c name
  | some t => c.targetAt {t with text := name}

abbrev EditCall.Plan.Resolves (p : EditCall.Plan) (c : Context) (site : Site) (op : Operation) :=
  p.site = site ∧ p.op = op ∧ op.handler c p.handler = .ok p.binding ∧ p.local? = c.localCalls[p.binding]?

private def callbackPlan (kind : HandlerKind) (c : Context) (site : Site) (op : Operation) :
    Read ({p : EditCall.Plan // p.Resolves c site op} × (Nat → Bool)) := do
  match h : op.operands with
  | handler :: store :: index :: state =>
    match selected : op.handler c handler with
    | .error e => throw e
    | .ok target =>
      let sig ← liftM (c.calls.lookup target)
      let args ← handlerArgs kind site op.range? sig target store state
      let fn? := c.localCalls[target]?
      if let some fn := fn? then
        for (place,mode) in fn.actuals do request place mode
      let names := (← get).scope.names
      let key ← checkpoint site
      let plan := EditCall.Plan.mk site op handler target store index state h args names key none fn?
      return (⟨plan,rfl,rfl,selected,rfl⟩,Surface.Frame.handlerReads kind sig)
  | _ => throw "missing resident edit arguments"

def Operation.issueEditor (c : Context) (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  let (plan,reads) ← callbackPlan .edit c site op
  plan.val.dispatch edge none reads

def Operation.issuePair (splitAt : Bool) (c : Context) (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  let (plan,reads) ← callbackPlan (if splitAt then .split else .ranges) c site op
  plan.val.dispatch edge (some (PairCall.pair splitAt)) reads

def Operation.issueRepeat (site : Site) (names : Names) (op : Operation) (edge : Continuation) : Read Unit := do
  match args : op.operands with
  | [dst,n,seed] =>
    let values ← Surface.Frame.handlerWords (@captureWord site) (fun _ => true) [names.argument n,names.argument seed]
    let start ← checkpoint site
    let plan := Repeat.Plan.mk site op names dst n seed args start
    effect site "buffer.repeat" (names.argument dst :: values) edge
    modify fun s => {s with program := {s.program with repeats := s.program.repeats.push plan}}
  | _ => throw "expected destination, count and seed for buffer.repeat"

def Operation.performIn (c : Context) (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  if op.invokes then
    return ← match c.targetAt op.callee with
      | .ok target => op.invoke site target edge
      | .error why => throw why
  let target := op.target
  if target = "edit.call" then return ← op.issueEditor c site edge
  if target = "buffer.repeat" then return ← op.issueRepeat site (← get).scope.names edge
  if target = "split.call" then return ← op.issuePair true c site edge
  if target = "ranges.call" then return ← op.issuePair false c site edge
  for dst in op.operands.take (Surface.Frame.wordResults target) do
    if Surface.Frame.simpleDestination dst && !(← get).hasPlace dst then discard <| introduce dst "word"
  let xs ← parts site target op.operands op.range?
  let args ← liftM (arguments c (← get).scope.names target xs)
  let args := if target matches "case" | "inject" then args.modify 1 SourceSlots.operandName else args
  if ["clear", "drop"].contains target && args.length > 1 then
    for arg in args do effect site target [arg]
  else effect site target args edge

def perform (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  op.performIn (← read) site edge

private def localWindow (calls : Surface.Frame.Callables) (formal : Source.Formal) :=
  calls.storageType? (formal.type.getD "") matches some (.slice _) | some (.view ..) | some .span | some (.named "mutslice" [_])

structure FrameInputs where
  callee : Callee
  inputs : List Input
  places : Bindings
  outputs : Bindings

/-- A complete frame names vacant positions and evaluates occupied ones.
    The ordinary, tested and joined forms use the same role mapping. -/
def Operation.frameInputs? (op : Operation) (site : Site) (edge : Continuation)
    (worker := false) : Read (Option FrameInputs) := do
  unless op.invokes do return none
  let some c ← callee? op.callee | return none
  unless c.receiver.isNone do return none
  let ctx ← read
  let calls := ctx.calls
  let original := c.signature
  let marked := !calls.frames.isEmpty && op.operands.any (Source.hasMarker · '%')
  if !marked && !worker && op.selections?.isNone && !original.logical then return none
  let actual := original.writtenFrame op.operands
  let bound := if calls.frames.isEmpty then actual else (actual.layout.atCut calls 0 op.operands).callee
  let written := op.selections?.getD (op.operands.map .place)
  let xs ← liftM (forwarded written (bound.frame.entry.map fun f => .place (Surface.Frame.frameKey f)) Windows.key)
  let place (x : Surface.Frame.CallOperand) := match x with
    | .place n => some n
    | _ => none
  let env ← get
  let replace := fun (_ : Surface.Frame.CallOperand) n => Surface.Frame.CallOperand.place n
  if marked && !env.uses.outer.isEmpty then
    for (n,m) in ← liftM (Surface.Frame.Closure.groupCaptures original calls
        ctx.source.declaration.header.file env.uses.outer (xs.map Windows.key)) do
      request n m
  let expanded? ← boundCut xs place replace (some original)
  let (bound,xs) ← match expanded? with
    | none => pure (bound,xs)
    | some row => do
      let names := row.map Windows.key
      let cut := ((original.writtenFrame names).layout.atCut calls 0 names).callee
      let env ← get
      let cursor : Surface.Cursor := {
        path := ctx.origin, tokens := #[], values? := c.caller.values?
        placeNames := env.scope.declared, fieldNames := env.scope.fieldNames}
      let args := row.map fun x => ({value := x,mode? := none} : Surface.Frame.FrameActual)
      let row := Surface.Frame.frameResidents op.callee args cut (inputViews ctx env) cursor
      pure (cut,row.map (·.value))
  let overlap := Surface.Frame.InputEdits.frameConflict bound xs id (← get).scope.names.place
    ((ctx.localCalls[c.target.text]?.map (·.actuals)).getD [])
  unless worker || op.selections?.isSome || overlap || (expanded?.isSome && xs.any (fun x => !(x matches .place ..))) do return none
  let fs := (bound.stagedInputs op.writebacks).frame.entry
  let c := if calls.frames.isEmpty then c else {c with signature := bound.withDeclaredGrants original calls}
  let c := if op.writebacks.isEmpty then c else {c with signature := c.signature.stagedInputs op.writebacks}
  unless fs.length == xs.length do return none
  let slots := fs.zip xs
  let separate := worker || !(edge matches .propagate) || !c.signature.retainsOnRefusal
  let env ← get
  unless separate || overlap || Windows.mayEdit xs do
    let selected ← slots.anyM fun (field,x) => do
      if x matches .resident .. then return true
      let .window root .. := x | return false
      if let .slot f := field then
        if localWindow calls f || Surface.Frame.Sibling.maySplit xs id env.scope.names.place x then return true
      unless Surface.Frame.requiredPlace field do return false
      return ((← nameType root).bind calls.storageType?).any (fun t => t.referent matches .array ..)
    unless selected do return none
  let mut inputs := #[]
  let mut outputs := #[]
  let mut places := []
  for (field,x) in slots do
    let role := Surface.Frame.frameKey field
    if let .place key := x then places := (role,key) :: places
    if let .slot f := field then
      if f.live then
        inputs := inputs.push (← c.inputAt env site f x)
        continue
    let .place key := x | throw "expected a result place or group"
    outputs := outputs.push (role,key)
  return some ⟨c,inputs.toList,places,outputs.toList⟩

def readOperation (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  if let some (.inr inputs) := op.actuals? then
    let f : Callee := {written:=op.callee,target:=op.callee,signature:=inputs.signature,caller:=(← syntaxContext)}
    let s ← get
    let given ← inputs.values.mapM fun (param,_,e) => f.inputAt s site param (.resident e)
    let args ← f.evaluate given (separate := true)
    return ← args.val.dispatch site edge fun continuation => do
      let mut names := args.val.inputs.map (·.slot)
      if let some (fixed,bindings) := f.signature.fixedInputs? (← get).scope.names.bindings names then
        modify fun s => {s with scope.names.bindings := bindings}
        names := fixed
      let tokens ← inputs.supply op.target names (fun x => captureWord site x)
      let operands ← liftM ((← read).calls.fieldArgs op.target tokens)
      perform site {op with operands := operands.words,actuals? := none} continuation
  -- Expanding a captured marker shifts later success writebacks.
  let op ← if op.writebacks.isEmpty then pure op else do
    let original := (← callee? op.callee).map (·.signature)
    let row ← boundCut (op.operands.zip op.writebacks) (some ∘ Prod.fst) (fun item n => (n,item.2)) original
    pure (row.elim op fun slots => {op with writebacks := slots.map Prod.snd})
  let some p ← op.frameInputs? site edge | return ← perform site op edge
  if ← p.callee.selectsResident p.inputs then
    unless op.policy matches .invoke do throw "an indexed edit requires an ordinary call"
    let dest ← p.callee.signature.successResults.mapM fun f => do
      let some key := p.places.lookup f.name | throw "expected a result place"
      if ← needsPlace key then return Destination.binding key true
      return Destination.place (← name key)
    discard <| p.callee.resident p.inputs (some dest) none (some edge) (some p.outputs)
  else
    let c ← read
    let kind ← liftM (op.policy.opcode c.calls (some c.origin) op.operands)
    issueFrame p.callee site p.inputs edge (some p.outputs) kind op.writebacks

end Vive.Compiler.Correspondence.Framed
