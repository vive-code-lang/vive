-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Program
import Vive.Compiler.Inspect.Site
import Vive.Editor.Holes.Source
import Vive.Editor.Holes.Frame

namespace Vive.Editor.Holes
open Core Compiler.Inspect
open Lean (Json toJson)

structure Peer where
  spelling : String
  worker : CheckedProc
  call : Surface.Frame.Callable
  emptyValue : Bool

abbrev Applications := Std.HashMap String (List (List Ty))

structure CallerLimit where
  goal : Requirements.Predicate
  bindings : TypeBindings.Env
  isolation : Thunk (Result CallRestrictions)

abbrev Limits := Std.HashMap String (List CallerLimit)

/-- Shared by every hole and completion in the snapshot. -/
structure Context where
  program : Edits.Program
  effects : Effects program.checked
  requirements : Requirements.Context
  callers : Std.HashMap String (List Requirements.Call)
  limits : Thunk (Result Limits)
  src : Core.Program
  applications : Thunk Applications
  unfinished : Std.HashSet String
  pending : Thunk Applications
  peers : List Peer
  names : Std.HashSet String
  types : Surface.Frame.TypeNames

/-- Both clients need the checked text. Only a full hole report needs
    the callee's bindings, effects and residual requirements. -/
structure Suggestion where
  text : String
  details : Thunk (List (String × Json)) := Thunk.pure []

instance : Lean.ToJson Suggestion where
  toJson s := Json.mkObj (("text",toJson s.text) :: s.details.get)

structure Reply where
  options : List Suggestion
  fields : Thunk (List (String × Json))

instance : Inhabited Reply := ⟨⟨[], Thunk.pure []⟩⟩

instance : Lean.ToJson Reply where
  toJson r := Json.mkObj (("completions",toJson r.options) :: r.fields.get)

private structure CallInputs where
  destinations : List (String × Nat)
  types : List (String × Ty)
  indices : Array Nat
  operands : Array String
  borrowed : List (Ty × Nat)
  copies : Array (Nat × Ty)
  shared : Bool

private structure CallOperand where
  name : String
  position : Nat
  formal : Slot
  input : Source.Formal
  loan : Bool

private structure Reuse where
  position : Nat
  first : Surface.Frame.CallMode
  taken : Option Nat

/-- A fresh loan gets its own place. Only direct uses of the same input
    count toward the snapshots Surface inserts. -/
private def occurrences (c : Surface.Frame.Callable) (indices : Array Nat) (bound : Array CallOperand) :=
  let uses := Analysis.groupRows (bound.toList.filter (!·.loan)) fun a => (indices[a.position]!,a.position,c.mode a.input)
  uses.filterMap fun _ rows => do
    let (k,mode) :: _ :: _ := rows | none
    return Reuse.mk k mode ((rows.find? (·.2 == .take)).map Prod.fst)

/-- Surface saves a scalar before a later move. Subsequent shared
    aggregate reads and references get private operands at entry. -/
private def Frame.snapshot (f : Frame) (ty : Ty) (k : Nat) (kind : Surface.Frame.CallMode)
    (roles : Reuse) : Bool := Id.run do
  let ⟨pos,first,moved?⟩ := roles
  unless kind matches .read | .value do return false
  if let some moved := moved? then
    return k < moved && ScalarInputs.scalarType f.body ty
  if pos == k || !(first matches .read | .value) then return false
  if ty matches .ref _ then return first == .read && kind == .read
  return ty.requiresUniqueActual && (ty.useParams f.src.records .duplicate).isSome &&
    (ty.useParams f.src.records .forget).isSome

private def Frame.pickInput (f : Frame) (name : String) (types : TypeBindings.Env)
    (indices : Array Nat) (expected : Ty) :=
  let fixed := TypeGrowth.isGround expected
  let bind (i : Nat) : Option (Nat × TypeBindings.Env) := do
    let actual := f.slots[i]!.ty
    if fixed then
      guard (expected == actual)
      return (i,types)
    let bs ← (TypeBindings.collect types expected actual).toOption
    guard (expected.subst bs == actual)
    return (i,bs)
  select name f.available (fun i => if indices.contains i then none else bind i) <|>
    (if indices.isEmpty then none else select name f.available bind)

/-- Result types and lender origins constrain the inputs of a candidate. -/
private def bindCall (ctx : Context) (f : Frame) (peer : Peer) : Option CallInputs := do
  let q := peer.worker
  let c := peer.call
  let outputs := c.successResults
  guard (outputs.length == f.destinations.length && !outputs.isEmpty)
  let dst := (outputs.map (·.name)).zip f.destinations
  let slots := f.slots
  let mut parents := []
  let mut types := []
  for (formal,i) in dst do
    let t ← q.decl.args.find? (·.name == formal)
    types ← (TypeBindings.collect types t.ty slots[i]!.ty).toOption
    guard (t.ty.subst types == slots[i]!.ty && !f.worker.decl.requiredReadOnly.contains i)
    if let some source := t.exactRoot? then
      if let some actual := slots[i]!.exactRoot? then parents := (source,actual) :: parents
  let mut indices := #[]
  let mut args := #[]
  let labels := Surface.Frame.inputLabels c.frame.logical
  let mut forward := !labels.isEmpty
  let inputs := c.inputs
  let mut borrowed := []
  let mut copies := #[]
  let mut shared := false
  let mut bound : Array CallOperand := #[]
  for (formal,k) in q.decl.args.zipIdx do
    unless formal.live do
      indices := indices.push (← dst.lookup formal.name)
      continue
    let label := (labels[formal.name]? <|> q.decl.sourceSlots.lookup formal.name).getD formal.name
    let preferred := (parents.lookup formal.name).elim label (Surface.Frame.inputLabel f.labels)
    let a ← inputs.find? (·.name == formal.name)
    let pick := f.pickInput preferred types indices
    let direct := pick formal.ty
    let (name,i,bindings) ← direct <|> do
      let .ref ty := formal.ty | none
      guard (c.mode a matches .read | .frame)
      pick ty
    shared := shared || indices.contains i
    let loan := direct.isNone
    forward := forward && !loan && name == label && slots[i]!.name == formal.name
    bound := bound.push ⟨name,k,formal,a,loan⟩
    indices := indices.push i
    types := bindings
  -- A later argument can change how Surface prepares the first one.
  let uses := if shared then occurrences c indices bound else {}
  for ⟨name,k,formal,a,loan⟩ in bound do
    let i := indices[k]!
    let reuse := if shared then uses[i]? else none
    let kind := c.mode a
    let readOnly := f.worker.decl.requiredReadOnly.contains i
    let slot := slots[i]!
    let text := Surface.spellPlace name
    if loan then
      -- A new reference can expose writable destinations in a stored field,
      -- even when only an existing caller supplies the concrete owner.
      if readOnly && slot.ty.owns then
        let arenas := ctx.effects.arenas.get.getD (.ofChecked ctx.program.checked)
        guard (!arenas.contains slot.ty && (TypeGrowth.isGround slot.ty ||
          (ctx.applications.get.getD f.body.name []).all fun ts =>
            !arenas.contains (slot.ty.subst (f.body.params.zip ts))))
      copies := copies.push (k,Ty.ref slot.ty)
      args := args.push ("&" ++ text)
      continue
    -- A physical worker can edit a private copy of a known scalar.
    -- A potentially owned input still lends its storage.
    let value := !c.logical && ScalarInputs.scalarType f.worker.decl slot.ty
    let mode := if value && (readOnly || reuse.isSome) then "" else kind.argument
    -- Retained, unborrowed scalars have identical live states in either place.
    let fresh := reuse.any fun roles => if c.logical then f.snapshot slot.ty k kind roles
      else value && slot.ty.requiresUniqueActual
    if fresh || (value && mode.isEmpty && c.captureMode a == .edit &&
        (!q.decl.liveOnExit true formal || !q.decl.liveOnExit false formal || SlotState.hasLoan f.live i)) then
      copies := copies.push (k,slot.ty)
    guard (!readOnly || mode.isEmpty || (slot.ty.isLoan && kind == .edit))
    if readOnly && !value && kind == .frame then
      borrowed := (slot.ty,k) :: borrowed
    args := args.push (if mode.isEmpty then text else mode ++ " " ++ text)
  return ⟨dst,types,indices,if forward then #[".."] else args,borrowed,copies,shared⟩

private def Frame.expectedTag (f : Frame) (name : String) :=
  f.destinations.any fun i => match f.slots[i]!.ty with
    | .named ty _ => f.src.records.any fun r => r.name == ty && r.cases.any (·.1 == name)
    | _ => false

/-- A pending override matters only if the caller can supply its exact tuple. -/
def canSelect (ctx : Requirements.Context) (caller : Proc) (types exact : List Ty) :=
  TypeBindings.matchesTuple types exact fun bs =>
    caller.bounds.isEmpty || (Requirements.checkArguments ctx.program.records caller bs).isOk

/-- A first concrete call can be absent from the effect table.
    Check only the workers selected by that call. -/
private def selectedSafe (ctx : Context) (app : ProcInstance) (policy : CallPolicy) : Bool := Id.run do
  let p := ctx.requirements.program
  let methods := p.methodReader 1
  let .ok root := methods.selectMethod app | return false
  let .ok reached := p.indexedInstances ctx.effects.targets methods [root] | return false
  let natives := ctx.effects.workers
  return reached.all fun i =>
    (policy == .noFault || !natives.external i.types) &&
    (ctx.effects.targets[i.name]!.violation? policy natives.nativeTypes matches .ok none)

private def settlesFault (ctx : Context) (app : ProcInstance) (held : List Ty) :=
  app.types.all TypeGrowth.isGround && held.any (fun ty => (ctx.requirements.disposal.val ty).isNone) &&
    selectedSafe ctx app .noFault

/-- Only a newly observed nonisolated call can change the resources or waits
    of a restricted caller. Recompute its effect trace through the marker. -/
private def restricted (ctx : Context) (f : Frame) (op : Op) (root : ProcInstance)
    (rule : Core.Effects.Policy) (isolation : Result CallRestrictions) : Result Unit := do
  let q := f.worker
  let ret := q.code.size
  let code := (q.code.set! f.pc (.step op ret (ret+1))).push (.ret (f.exits.getD true))
  let procs := ctx.effects.targets.insert q.decl.name (q.withCode (code.push (.ret false)))
  let trial : Core.Effects.Context := ⟨ctx.program.checked,procs,← isolation⟩
  if rule == .deadlockFree && f.exits.isNone then
    -- A later operation can release a lock acquired at a local assignment.
    discard <| Core.Effects.infer trial root
  else Core.Effects.check trial root rule

private def respectsCallers (ctx : Context) (f : Frame) (op : Op) : Bool := Id.run do
  unless f.body.deadlockFree || ctx.callers.contains f.body.name do return true
  let .call name ts .. := op | return true
  let .ok limits := ctx.limits.get | return false
  for ⟨goal,bs,mask⟩ in limits.getD f.body.name [] do
    let types := TypeBindings.substTuple ts bs
    let permit := fun (policy : CallPolicy) (r : CallRestrictions) =>
      !r.external types && match r.callEffect name types with
        | .safe => true
        | .excluded => false
        | .conditional => !types.all TypeGrowth.isGround || selectedSafe ctx ⟨name,types⟩ policy
    match goal with
    | .disposeOnFault .. => unless permit .noFault ctx.effects.faults do return false
    | .isolated _ => unless permit .isolated ctx.effects.isolation do return false
    | .workerSafe _ => unless permit .concurrent ctx.effects.workers do return false
    | .restricted root rule =>
      unless permit .isolated ctx.effects.isolation ||
          (permit .concurrent ctx.effects.workers && (restricted ctx f op root rule mask.get).isOk) do return false
    | _ => pure ()
  return true

/-- Only selected defaults contribute their guarded obligations. -/
private def active (ctx : Context) (bs : TypeBindings.Env) (use : Requirements.Use) : Bool := Id.run do
  if use.selectedBodies.any (fun app =>
      let i := app.subst bs
      (ctx.requirements.methods.get.read.target? i.name i.types).isSome) then return false
  let .disposeOnFault site ty := use.goal | return true
  let app := site.subst bs
  return ctx.effects.faults.callEffect app.name app.types != .conditional || !settlesFault ctx app [ty.subst bs]

/-- A binding discharged at a concrete caller can expose duties of the
    worker, including other method applications hidden behind helpers. -/
private def bindingDuties (ctx : Context) (caller : Requirements.Call) (site : ProcInstance) :
    Result (List ProcInstance) := do
  let some q := ctx.effects.targets[site.name]? | return []
  let some inst := ctx.effects.implementation? q site.types | return []
  let worker := ctx.effects.targets[inst.name]!
  let edge := {caller with bindings := worker.decl.params.zip inst.types}
  let mut nested := []
  for use in ctx.program.requirements.getD inst.name [] do
    if active ctx edge.bindings use then
      discard <| edge.forward ctx.requirements ⟨inst.name,use⟩
      if let .binding app := use.goal then nested := app.subst edge.bindings :: nested
  return nested

private def forward (ctx : Context) (fact : Requirements.Fact) (caller : Requirements.Call) :
    Result (List Requirements.Fact) := do
  unless active ctx caller.bindings fact.use do return []
  if let .binding app := fact.use.goal then
    let site := app.subst caller.bindings
    if site.types.all TypeGrowth.isGround then
      discard <| Analysis.Reachable.extendFromRoots [site] (bindingDuties ctx caller) {}
  caller.forward ctx.requirements fact

private def obligations? (ctx : Context) (f : Frame) (op : Op) (impl : Option ProcInstance)
    (captured : List Ty) : Option (List Requirements.Fact) := do
  let mut site ← Requirements.select ctx.effects.targets ctx.effects.faults (.step op 0 0) f.pc
  if let some (app,args) := site.conditional then
    if settlesFault ctx app (site.held f.worker args) then site := {site with conditional := none}
  let copies := captured.eraseDups.flatMap fun ty =>
    [Requirements.Use.direct (.property .duplicate ty) f.body.location "dup",
     Requirements.Use.direct (.property .forget ty) f.body.location "discarded value"]
  let uses := copies ++ site.uses f.worker ctx.program.checked ctx.requirements.method?
  let mut facts ← (uses.flatMapM (Requirements.reduce ctx.requirements f.body.name)).toOption
  if let some (callee,edge) := site.call f.worker then
    let (name,caller) := impl.elim (callee,edge) fun inst =>
      let worker := ctx.effects.targets[inst.name]!
      (inst.name,{edge with bindings := worker.decl.params.zip inst.types})
    let uses := ctx.program.requirements.getD name []
    let more ← (uses.flatMapM fun use => forward ctx ⟨name,use⟩ caller).toOption
    facts := facts ++ more
  let callers := fun (fact : Requirements.Fact) =>
    (ctx.callers.getD fact.procedure []).flatMapM fun c =>
      if c.bindings.isEmpty then pure [] else forward ctx fact c
  guard (facts.isEmpty || (Analysis.Reachable.extendFromRoots facts callers {}).isOk)
  return facts

/-- Substitution can reveal an arena or choose who borrows a known one. -/
private def loanSites (ctx : Context) (f : Frame) : List TypeBindings.Env := Id.run do
  if f.body.params.isEmpty then return []
  let some arenas := ctx.effects.arenas.get | return []
  let fixed := f.slots.any fun s => arenas.contains s.ty
  return (ctx.applications.get.getD f.body.name []).filterMap fun args =>
    if fixed || args.any arenas.contains then some (f.body.params.zip args) else none

/-- Protocol admission follows names even at an open dispatch. A fault at
    this marker checks the grants retained by all of its existing callers. -/
private def canFault (ctx : Context) (f : Frame) : Bool := Id.run do
  if f.held.used then return false
  let p := ctx.program.checked
  unless ctx.callers.contains f.body.name && p.procs.any Capabilities.usesSchedule do return true
  let q := f.worker.withCode (f.worker.code.set! f.pc .fault)
  let trial := p.procs.map fun (d : CheckedProc) => if d.decl.name == q.decl.name then q else d
  return (Capabilities.check {p with procs := trial}).isOk

/-- Keep the source indices for obligations and reports. The transfer
    uses private indices for values and newly borrowed references. -/
private def Frame.callFrame (f : Frame) (indices : Array Nat) (copies : Array (Nat × Ty)) (logical : Bool) :
    Option (Frame × Array Nat × List Ty) := do
  if copies.isEmpty then return (f,indices,[])
  let mut physical := indices
  let mut inputs := #[]
  let mut captured := []
  for (k,ty) in copies do
    let i := indices[k]!
    physical := physical.set! k (f.slots.size + inputs.size)
    inputs := inputs.push (i,ty)
    if logical && !ty.isLoan && !TypeGrowth.isGround ty then captured := ty :: captured
  return (← f.stageInputs? inputs,physical,captured.reverse)

private def preservesLoans (ctx : Context) (q : CheckedProc) (ts : List Ty)
    (borrowed : List (Ty × Nat)) (loans : Thunk (List TypeBindings.Env)) :=
  ctx.effects.preservesStorage q ts borrowed && loans.get.all fun bs =>
    ctx.effects.preservesStorage q (TypeBindings.substTuple ts bs)
      (borrowed.map fun (ty,k) => (ty.subst bs,k))

private def sharedInputs (ctx : Context) (f : Frame) (logical : Bool) (target : CheckedProc)
    (ts : List Ty) (indices : List Nat) (reads : Thunk ScalarReads) : Bool := Id.run do
  let p := ctx.program.checked
  for (i,k) in ScalarInputs.candidateArguments f.slots f.slots.size indices do
    if f.slots[i]!.ty.isView then
      unless BankEffects.needsSelection p f.body ts do
        let key := (ProcInstance.mk target.decl.name ts,k)
        unless (BankEffects.shared p.methods ctx.requirements.banks.get key (fun _ => false)).isOk do return false
    else if logical && !(reads.get.allowed k) then return false
  return true

private def Frame.checkExits? (frame : Frame) (q : CheckedProc)
    (dst : List (String × Nat)) (indices : Array Nat) (physicalOp : Op)
    (infallible : Bool) : Option Unit := do
  let (yes,no) ← (frame.transfer physicalOp).toOption
  let mut yes := yes
  -- A callee may return a taken input in its original place.
  for (formal,i) in q.decl.args.zip indices.toList do
    if let some dest := dst.lookup formal.name then
      if dest != i then
        let (state,_) ← (Check.effect frame.src frame.body yes (.move i dest)).toOption
        yes := state
  guard (frame.finish yes frame.exits).isOk
  guard (infallible || (frame.finish no (some false)).isOk)

/-- Validate the selected call, its residual obligations and both exits. -/
private def call? (ctx : Context) (f : Frame) (loans : Thunk (List TypeBindings.Env)) (fault : Thunk Bool)
    (peer : Peer) : Option Suggestion := do
  let ⟨dst,types,indices,args,borrowed,copies,shared⟩ ← bindCall ctx f peer
  let q := peer.worker
  let slots := f.slots
  let (frame,physical,captured) ← f.callFrame indices copies peer.call.logical
  let actuals := physical.toList.map fun i => (i,none)
  let methods := ctx.requirements.methods.get.read
  let caller := Check.Caller.indexed frame.body frame.slots
  let ts ← (if q.decl.interfaceMember.isSome then
    Check.callTypes q.decl caller [] (actuals.map some) methods
    else Check.inferredCallTypes q.decl.name q.decl.params types).toOption
  let physicalOp ← (Check.resolveCall ctx.src methods caller q.decl ts actuals).toOption
  let .call worker ts _ windows := physicalOp | none
  let op := if copies.isEmpty then physicalOp else Op.call worker ts indices.toList windows
  let target ← ctx.effects.targets[worker]?
  let impl := ctx.effects.implementation? target ts
  guard (!ctx.unfinished.contains (impl.elim worker (·.name)))
  if !f.body.params.isEmpty && !ts.isEmpty && impl.isNone then
    guard (!(ctx.pending.get.getD worker []).any (canSelect ctx.requirements f.body ts))
  let reads := ctx.effects.selectedReads target ts
  if shared then guard (sharedInputs ctx frame peer.call.logical target ts physical.toList reads)
  guard (preservesLoans ctx target ts borrowed loans)
  guard (!ctx.effects.faults.blocked.contains worker || fault.get)
  guard (respectsCallers ctx f op)
  frame.checkExits? q dst indices physicalOp (ctx.effects.withoutErr.contains worker)
  let obligations ← obligations? ctx f op impl captured
  let text := if peer.emptyValue then "..0" else
    let name := Surface.Driver.quotedWorker? peer.spelling args.isEmpty (f.expectedTag peer.spelling)
    name.getD (Surface.spellTarget peer.spelling) ++ "(" ++ String.intercalate ", " args.toList ++ ")?"
  let details := Thunk.mk fun _ =>
    let bindings := indices.toList.map fun i => slots[i]!.name
    let call := JsonOutput.object <| callInfo ctx.effects target ts bindings impl reads
    [("call",toJson call),("requirements",toJson (obligations.map fun r => Declarations.requirement false r.use))]
  return {text,details}

private def payloads (ctx : Context) (f : Frame) : List Suggestion :=
  let loans := deferredIndex fun _ => loanSites ctx f
  let fault := deferredIndex fun _ => canFault ctx f
  (f.simple ctx.types.resolve).foldr (fun text rest => {text} :: rest) (ctx.peers.filterMap (call? ctx f loans fault))

/-- Resolve each inverse once, using the same slot and layout checks as an
    emitted scope action. Taken scalar clears follow lexical cleanup. -/
private def closingAt (src : Core.Program) (body : Proc)
    (actions : Source.LabelCleanup) (logical : Option Source.LogicalCall) : Result Closing := do
  let operands := Thunk.mk fun _ => Check.OperandScope.ofProc body
  let mut yes := #[]
  let mut no := #[]
  for (onSuccess,words) in actions do
    let op ← Check.resolveDataOp src operands.get words
    -- An unused local loan may already end before the suspended jump.
    let op := match op with
      | .drop i =>
        if i ≥ operands.get.arguments && (operands.get.slot i).ty.isLoan then Op.endLoans [i] else op
      | _ => op
    if onSuccess then yes := yes.push op
    no := no.push op
  if let some frame := logical then
    for n in frame.consumed.names do
      let i ← operands.get.index n
      let slot := operands.get.slots[i]!
      unless ScalarInputs.scalarType body slot.ty do continue
      unless body.liveOnExit true slot do yes := yes.push (.clear i)
      unless body.liveOnExit false slot do no := no.push (.clear i)
  return {yes, no}

/-- Core keeps field partitions open between instructions. Lower the
    straight-line lexical cleanup and return with the same plan. -/
private def Closing.restore (c : Closing) (src : Core.Program) (body : Proc)
    (slots : Array Slot) : Result Closing := do
  let mut builder : Check.PlaceOperands.Builder := {slots := #[]}
  for slot in slots do
    match slot.placeHome with
    | none => builder := builder.push slot
    | some (root,0) => builder := (← builder.expose src.records body root).1
    | some _ => pure ()
  let scope : ProcedureScope := {procs := src.procs}
  let line : Line := {location := body.location, content := .text []}
  let emit := fun (b : Check.PlaceOperands.Block) ins => b.emit builder.plan scope body slots ins line
  let close := fun (actions : Array Op) ok =>
    let body := actions.foldl (fun b op => emit b (.step op 0 0)) {}
    (emit body (.ret ok)).ops.filterMap fun ins =>
      match ins with | .step op .. => some op | _ => none
  return {yes := close c.yes true, no := close c.no false}

/-- A nested opening uses the physical parent as its projection root.
    Parents precede fresh fields. Rebuild source paths in that order,
    preferring explicit bindings over projections of the same slot. -/
private def openedPlaces (body : Proc) (labels : Std.HashMap String String)
    (aliases : List (String × String)) : Std.HashMap String String × List (String × String) := Id.run do
  let mut names := Std.HashMap.ofList (aliases.map Prod.swap)
  unless aliases.any (fun a => a.1.contains '.') do return (names,aliases)
  let project := fun (names : Std.HashMap String String) (name : String) =>
    match Identifier.qualified name with
    | none => name
    | some (parent,field) =>
      match names[parent]? <|> labels[parent]? with
      | none => name
      | some root => root ++ "." ++ field
  for slot in body.slots do
    if let some n := names[slot.name]? then names := names.insert slot.name (project names n)
  return (names,aliases.map fun (n,i) => (project names n,i))

/-- An update may leave the parent vacant and its fields in live slots.
    Keep the parent's source spelling while walking those partitions. -/
private def liveInputs (slots : Array Slot) (live : Check.Live)
    (labels bySlot : Std.HashMap String String) (written shadowed : Std.HashSet String) :
    List (String × Nat) := Id.run do
  let mut names : Array (Option String) := #[]
  let mut visible := []
  for h : i in [:slots.size] do
    let slot := slots[i]
    let name? := bySlot[slot.name]? <|> do
      if let some (parent,_) := slot.placeHome then
        return (← names[parent]!) ++ "." ++ Identifier.short slot.name
      guard (labels.contains slot.name || written.contains slot.name)
      let name := Surface.Frame.inputLabel labels slot.name
      guard (!shadowed.contains name)
      return name
    names := names.push name?
    if let some name := name? then
      if live[i]!.present == some true then visible := (name,i) :: visible
  return visible.reverse

def frameReply (ctx : Context) (q : CheckedProc) (decl : Source.Declaration)
    (hole : Hole) (site : Compiler.Inspect.Site) : Result Reply := do
  let kind := hole.kind
  let bindings := (decl.labelPlaces.lookup hole.marker).getD []
  let duties := fun label => (decl.labelDuties?.bind (·.lookup label)).getD {}
  let pending := duties hole.marker
  let (aliases,tasks) := match kind with
    | .assign _ (some before) => ((decl.labelPlaces.lookup before).getD [],(duties before).tasks)
    | _ => (bindings,pending.tasks)
  let body := site.body
  let logical := if hole.raw then none else decl.procedure.bind (·.frame.logical)
  let labels := Surface.Frame.inputLabels logical
  let (bySlot,aliases) := openedPlaces body labels aliases
  let names ← match kind with
    | .exit ok => do
      let some frame := logical | throw "return payload requires a logical procedure"
      pure (if ok then frame.success else frame.failure)
    | .assign n _ =>
      if let some slot := bindings.lookup n then pure [slot]
      else
        let parts := n.splitOn "."
        let root := (bindings.lookup parts.head!).getD parts.head!
        pure [parts.tail!.foldl (fun place field =>
          let key := place ++ "." ++ field
          (bindings.lookup key).getD key) root]
    | _ => pure []
  let dests ← names.mapM (Check.slotIndex body)
  let exit? := if let .exit ok := kind then some ok else none
  let mut options : List Suggestion := []
  if let some live := site.live then
    let slots := body.slots.toArray
    let shadowed := Std.HashSet.ofList (aliases.map Prod.fst)
    let available := liveInputs slots live labels bySlot ctx.names shadowed
    let places := Check.Places.ofSlots slots
    let closing ← closingAt ctx.src body pending.actions logical
    let closing ← if places.isSome then closing.restore ctx.src body slots else pure closing
    let f : Frame := {
      src := ctx.src, worker := q, pc := site.pc, body, live, held := site.held.getD {}, slots, available, tasks, labels, places
      loans := Check.PlaceLoans.ofState places slots live
      closing, exits := exit?, destinations := dests }
    if kind == .statement then
      for ok in [true,false] do
        let head := if hole.raw then (if ok then "return ok" else "return err")
          else (if ok then "return" else "fail")
        if (f.finish live (some ok)).isOk then
          options := options ++ [{text := head}]
        else if let some frame := logical then
          let destinations ← (if ok then frame.success else frame.failure).mapM (Check.slotIndex body)
          let values := payloads ctx {f with exits := some ok, destinations}
          options := options ++ values.map fun v => {v with text := head ++ " " ++ v.text}
      options := options ++ (f.awaits true).map fun text => {text}
    else options := payloads ctx f
  let fields := Thunk.mk fun _ =>
    let expected := dests.map fun i =>
      let s := body.slots[i]!
      let name := if let .assign n _ := kind then n else slotDisplay s.name
      let bounds := match s.ty with
        | .integer (.interval _ lo hi) => [("bounds",toJson (JsonOutput.encode (lo,hi)))]
        | _ => []
      Json.mkObj ([("name",toJson name),("type",toJson (ctx.types.resolve s.ty.spelling)),("origins",toJson s.roots)] ++ bounds)
    let places := labels.toList.map (fun (slot,name) => (name,toJson slot)) ++
      aliases.map fun (name,slot) =>
        (name,toJson (((tasks.lookup name).map (·.ticket)).getD slot))
    [("expected",toJson expected),("places",Json.mkObj places),
     ("exit",toJson (exit?.map fun ok => if ok then "ok" else "err"))]
  return {options,fields}

end Vive.Editor.Holes
