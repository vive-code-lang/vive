-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Render
import Vive.Compiler.Correspondence.Framed.CallInputs
import Vive.Compiler.Correspondence.Framed.ChildForward
import Vive.Surface.Frame.OperationSyntax

/-! Calls have one ordered physical frame and two publication plans.
    On refusal an unbound fresh result is disposed. A bound result is
    published before the enclosing refusal handler resumes. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Source.Targets (HandlerKind)
open Surface.Frame (Callable)

inductive Destination where
  | temporary
  | place (resolved : String)
  | binding (key : String) (fresh : Bool)

def Destination.type? : Destination → Read (Option String)
  | .temporary => pure none
  | .place n => typeOf n
  | .binding key true => do
    let c ← read
    return c.source.defaults.hint? c.calls.nominals key
  | .binding key false => nameType key

private def resultHints (dest : Option (List Destination)) (expected : Option String) :=
  dest.elim (pure [expected]) (·.mapM Destination.type?)

def Destination.allocate (d : Destination) (ty : String) : Read String :=
  match d with
  | .temporary => Framed.temporary ty
  | .place n => pure n
  | .binding key true => introduce key ty
  | .binding key false => writablePlace key

private def instanceFor (sig : Callable) (actual : Analysis.Associations String String) (dest : List Destination)
    (expected : Option String) (hints : Bindings) (physical : Bool) : Read Callable := do
  if sig.typeParams.isEmpty then return sig
  let inputs ← sig.inputs.filterMapM fun f => do
    let place := (actual.lookup f.name).get!
    let ty := hints.lookup f.name <|> (← typeOf place) <|> Surface.Frame.immediateType? place
    return ty.map (f, ·)
  let results ← (sig.successResults.zip dest).filterMapM fun (f, d) => do
    return (← d.type?).map (f, ·)
  liftM ((← read).calls.inferExpression sig (inputs ++ results).toArray expected physical)

structure CallFrame where
  signature : Callable
  inputs : Analysis.Associations String String
  vacant : Analysis.Associations String String
  destinations : Option Bindings
  repack : List Surface.Frame.Close := []

def CallFrame.operand (cs : CallFrame) (f : Source.Field) :=
  ((if Surface.Frame.requiredPlace f then cs.inputs else cs.vacant).lookup (Surface.Frame.frameKey f)).get!

def CallFrame.slot (cs : CallFrame) (f : Source.Formal) := cs.operand (.slot f)

def CallFrame.row (cs : CallFrame) := cs.signature.frame.entry.map cs.operand

/-- An occupied slot selects its input. Vacant slots, storage groups and
    capabilities select the destinations recorded under their frame keys. -/
theorem CallFrame.actual (cs : CallFrame) {i : Nat} (formal : cs.signature.frame.entry[i]? = some f)
    (found : (if Surface.Frame.requiredPlace f then cs.inputs else cs.vacant).lookup
      (Surface.Frame.frameKey f) = some place) : cs.row[i]? = some place := by
  simp [CallFrame.row, formal, CallFrame.operand, found]

def needsPlace (key : String) : Read Bool := do
  unless Surface.Frame.simpleDestination key do return false
  unless (← get).hasPlace key do return true
  return (← nameType key).isNone

/-- A vacant position has the type selected for the formal. For a
    returned record with a loan, its anchor names the actual root. -/
def freshResults (site : Site) (layout : Surface.Frame.CallLayout) (written : List String)
    (store : Option (HandlerKind × String) := none) (literals := false)
    (captured? : String → Option String := fun _ => none) : Read (List String × List String) := do
  let skip := store.elim 0 (·.1.roles)
  let c ← read
  let callee := layout.callee
  let (formals,args) := layout.individuals skip written
  -- The selected adapter must match the entire handler specialization.
  let resolved ← c.calls.inferPlaces callee store (formals.zip args) nameType (c.source.defaults.hint? c.calls.nominals) (allTypes := store.isSome)
  let callee := resolved.toOption.getD callee
  let values ← if !literals then pure written else
    callee.handlerNumerals store c.source.environment.shapes written fun ty op vs => do
      let n ← temporary ty
      effect site op (n :: vs)
      return n
  let named := (formals.map (·.name)).zip args
  let typeOf := callee.frame.withTypes id
  for (f, key) in (callee.frame.formals.drop skip).zip args do
    if !f.live && key != "_" && (← needsPlace key) then
      let spelling := (typeOf f).getD "word"
      let names := (← get).scope.names
      let place := c.calls.resultPlace spelling fun n => match named.lookup n with
        | some arg => names.argument arg
        | none => (captured? n).getD (names.argument n)
      let dst ← introduce key place.ty
      beginResult site dst place.ty
  return (callee.inferred,values)

def CallFrame.physical (site : Site) (worker : Callee) (inputs outputs : Bindings) : Read CallFrame := do
  let sig := worker.signature.writtenFrame (outputs.map Prod.snd)
  let frame : CallFrame := {signature := sig, inputs := .ofList inputs, vacant := .ofList outputs, destinations := none}
  let inferred ← if outputs.isEmpty && sig.typeParams.isEmpty then pure sig.inferred else do
    let mut row := frame.row
    if let some (actuals,bindings) := sig.fixedInputs? (← get).scope.names.bindings row then
      modify fun s => {s with scope.names.bindings := bindings}
      row := actuals
    let captured? := Surface.Frame.LocalCall.lender? (← read).localCalls worker.target.text
    Prod.fst <$> freshResults site sig.layout row (captured? := captured?)
  let vacant ← outputs.mapM fun (key,place) => do return (key,← name place)
  return {frame with vacant := .ofList vacant, signature.inferred := inferred}

def CallFrame.prepare (site : Site) (worker : Callee) (inputs : Bindings) (outs : Option (List Destination))
    (expected : Option String) (declared : List String) (hints : Bindings := []) (physical := false) : Read CallFrame := do
  let inputs := Analysis.Associations.ofList inputs
  let callee ← instanceFor worker.signature inputs (outs.getD []) expected hints physical
  let calls := (← read).calls
  let typeOf := callee.frame.withTypes id
  let captures := (← read).localCalls
  let storage := fun f => calls.resultPlace ((typeOf f).getD "word") fun n =>
    (inputs.lookup n <|> Surface.Frame.LocalCall.lender? captures worker.target.text n).getD n
  let destinations ← outs.mapM fun places => do
    let success := callee.results true (some typeOf)
    unless places.length = success.length do throw "result binding arity"
    (success.zip places).mapM fun (f, d) => do
      let ty := (storage f).ty
      let dst ← d.allocate ty
      if physical && (d matches .binding _ true) && (← get).scope.inner then beginResult site dst ty
      return (f.name, dst)
  let vacants := callee.frame.formals.filter (!·.live)
  let st ← get
  let ctx ← read
  let results := (destinations.getD []).map Prod.snd
  let reuse := Surface.Frame.Callables.freshResults results declared st.newlyDeclared
  let fresh ← vacants.mapM fun f => do
    let place := storage f
    let env ← get
    let dst := (destinations.bind (·.lookup f.name)).filter fun n =>
      let target := ctx.source.environment.shapes.placeType? env.types n
      physical || place.directTo callee ctx.source.environment.shapes target ||
        (st.singleVisit && reuse.get n && target.any (calls.inlineResult place.ty))
    let slot ← dst.elim (resultSlot site place.ty (scratch := outs.isNone)) pure
    return (f.name, slot)
  return {signature := callee,inputs,vacant := .ofList fresh,destinations}

inductive Transfer where
  | publish (src dst : String)
  | release (src : String)

def CallFrame.transfer (cs : CallFrame) (f : Source.Formal) : Transfer :=
  let src := cs.slot f
  match Surface.Frame.refusalBinding? (cs.destinations.bind (·.lookup f.name)) with
  | some dst => .publish src dst
  | none => .release src

def freshRefusal (c : Callable) :=
  let declared := c.failureResults.map (·.name)
  c.frame.formals.filter (fun f => !f.live && declared.contains f.name)

def CallFrame.refused (cs : CallFrame) :=
  (freshRefusal cs.signature).map cs.transfer

/-- Only fresh slots carried by the refusal exit move or dispose a
    value. A live input and a success-only result are outside this plan. -/
theorem CallFrame.refusal_iff (cs : CallFrame) :
    t ∈ cs.refused ↔ ∃ f ∈ cs.signature.frame.formals, f.live = false ∧
      f.name ∈ cs.signature.failureResults.map (·.name) ∧ cs.transfer f = t := by
  simp only [CallFrame.refused, freshRefusal, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, and_assoc]

def failureDestination (results : CallOutputs) (bound : Bool) (key : String) :=
  if bound then Surface.Frame.refusalBinding? ((results.places.find? (·.formal == key)).map CallResult.destination)
  else none

def failureRoles (c : Callable) (results : CallOutputs) (bound : Bool) :=
  (freshRefusal c).map (fun f => (f.name,failureDestination results bound f.name))

theorem failure_role {c : Callable} :
    (key,dst) ∈ failureRoles c results bound ↔
      (∃ f ∈ c.frame.formals, f.name = key ∧ f.live = false) ∧
      key ∈ c.failureResults.map (·.name) ∧ failureDestination results bound key = dst := by
  simp only [failureRoles,freshRefusal,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem,Prod.mk.injEq]
  constructor
  · rintro ⟨f,⟨member,live,fresh⟩,rfl,eq⟩
    exact ⟨⟨f,member,rfl,live⟩,fresh,eq⟩
  · rintro ⟨⟨f,member,rfl,live⟩,fresh,eq⟩
    exact ⟨f,⟨member,live,fresh⟩,rfl,eq⟩

private def CallFrame.failure (cs : CallFrame) : List Issue :=
  (freshRefusal cs.signature).map fun f =>
    match cs.transfer f with
    | .release p => .release ⟨f.name,p⟩
    | .publish p dst => .send ⟨f.name,p,dst⟩

/-- The edit has the lexical scope of an opening around the invocation.
    Retain the same authored operands and observations in that scope. -/
def CallFrame.openPositions (cs : CallFrame) (site : Site) (args : Arguments) :
    Read ({a : Arguments // a.supplied = args.supplied ∧ a.inferred = args.inferred ∧ a.formals = args.formals} × CallFrame) := do
  let ctx ← read
  let st ← get
  let mut projections := args.scope.names.projections
  let mut edits := []
  for f in cs.signature.frame.formals do
    if f.mode != .edit then continue
    let some arg := cs.inputs.lookup f.name | continue
    let some (root,ty) := ctx.source.environment.shapes.positionEdit? st.types cs.inputs.lookup f arg | continue
    let child ← temporary ty
    effect site "unpack" [root,child]
    register site ["pack",root,child]
    projections := projections.insert arg child
    edits := (f.name,child) :: edits
  if edits.isEmpty then return (⟨args,rfl,rfl,rfl⟩,cs)
  let repack := (← get).scope.closing.takeWhile (·.id > st.lastClose)
  retainLenders st.scope []
  let scope := {args.scope with names.projections := projections}
  let changes := Analysis.Associations.ofList edits
  let row := args.inputs.map fun x => {x with actual := (changes.lookup x.formal).getD x.actual}
  if h : Observes scope args.expanded row then
    have names : row.map NamedInput.formal = args.formals.map Source.Formal.name := by
      rw [←args.names]
      simp only [row,List.map_map]
      rfl
    have count : args.expanded.length = row.length := by simp only [row,List.length_map,args.count]
    let onRefusal := some (repack ++ args.onRefusal.getD st.scope.rescue.closing)
    let bound := {args with inputs := row,scope,observations := h,names,count,onRefusal}
    let inputs := ⟨fun k => changes.lookup k <|> cs.inputs.lookup k⟩
    return (⟨bound,rfl,rfl,rfl⟩,{cs with inputs,repack})
  throw "position edit changed a captured input"

private structure Routes where
  span : String × String
  failure? : Option CallOutputs

private def CallFrame.invoke (cs : CallFrame) (t : Surface.Token) (inputs : List NamedInput)
    (edge : Core.Check.Continuation) : Read Routes := do
  let site := t.toSite
  let call : Core.Check.Continuation → Read (String × String) := fun route => do
    let first ← checkpoint site
    let ranges := Analysis.Associations.ofList (inputs.filterMap fun x => x.bounds?.map (x.formal,·))
    let row := cs.signature.frame.formals.map fun arg => (ranges.lookup arg.name).getD (cs.slot arg)
    effect site "call" (cs.signature.applied t.text :: Source.Call.given row) route
    let last ← checkpoint site
    return (first,last)
  let failed := cs.failure
  if failed.isEmpty then return ⟨← call edge,none⟩
  let ready ← label
  let refused ← label
  let span ← call (.branch ready refused)
  mark site refused
  for tr in failed do
    match tr with
    | .release p => effect site "drop" [p.place]
    | .send x => publishValue site x.held x.destination
  let last ← checkpoint site
  decline site
  mark site ready
  return ⟨span,some ⟨failed,some refused,last⟩⟩

def CallFrame.remaining (cs : CallFrame) (args : Arguments) (ok : Bool) : Read (List Surface.Frame.Close) := do
  if args.owners.isEmpty then return []
  let lenders := (← read).calls.resultLenders cs.signature (results := cs.signature.results ok)
  let mut owners := args.owners
  if !cs.signature.logical && owners.any (!·.onSuccess) then
    let live := if ok then cs.signature.frame.ok else cs.signature.frame.err
    let kept := live.withLive fun alive => Std.HashSet.ofList ((cs.signature.inputs.filter alive).map (·.name))
    owners := owners.map fun o => {o with onSuccess := o.returned kept}
  let (held,done) := owners.partition (Surface.Frame.TemporaryOwner.lent lenders)
  for step in held.reverse do register step.site step.words
  return done.map (·.toClose)

private def CallFrame.accepted (cs : CallFrame) (site : Site) (args : Arguments) : Read CallOutputs := do
  let first ← checkpoint site
  releaseInputs cs.repack
  let saved ← cs.signature.successResults.mapM fun f => do
    let src := cs.slot f
    if !f.live then return src
    let dst ← resultSlot site ((← typeOf src).getD (f.type.getD "word"))
    effect site "move" [src, dst]
    return dst
  -- Publish the original results before releasing borrowed temporaries
  -- and performing any conversion requested by the caller.
  let mut direct := cs.destinations
  if let (some [(_,dst)], [src]) := (direct,saved) then
    let ctx ← read
    let conversion ← cs.signature.resultConversion?
      ctx.source.environment.shapes ctx.calls.storageType? typeOf src (some dst) none
    if conversion.isSome then
      direct := none
  let results ← match direct,saved with
    | some destinations,_ => do
      let dst := destinations.map Prod.snd
      for (src,target) in saved.zip dst do publishValue site src target
      pure dst
    | none,_ => pure saved
  let last ← checkpoint site
  releaseInputs (← cs.remaining args true)
  let row := ((cs.signature.successResults.zip saved).zip results).map fun ((f,h),dst) =>
    Issue.send ⟨f.name,h,dst⟩
  return ⟨row,some first,last⟩

def Callee.symbol (callee : Callee) (ctx : Context) :=
  (ctx.localCalls[callee.target.text]?).elim callee.target.text (·.target)

def Callee.workerSignature (c : Callee) (ctx : Context) :=
  ChildForward.signature ctx.source (c.symbol ctx)

def Callee.prepare (callee : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String) (edge : Option Core.Check.Continuation) :
    Read ({a // callee.Written given a} × CallFrame) := do
  let declared := (← get).newlyDeclared
  let supplied ← callee.evaluate given false (resultHints dest expected)
  let frame ← CallFrame.prepare callee.target.toSite callee supplied.val.row dest expected declared [] edge.isSome
  let (bound,frame) ← frame.openPositions callee.target.toSite supplied.val
  have written : callee.Written given bound.val := by
    simp only [Callee.Written,bound.property.1,bound.property.2.1,bound.property.2.2]
    exact supplied.property
  return (⟨bound.val,written⟩,frame)

private def Callee.dispatch (callee : Callee) (supplied : Arguments) (frame : CallFrame)
    (bound : Bool) (edge : Option Core.Check.Continuation := none) : Read (List String) := do
  let span ← supplied.invoke (frame.invoke callee.target supplied.inputs (edge.getD .propagate))
  let results ← frame.accepted callee.target.toSite supplied
  unless results.names = callee.signature.successResults.map (·.name) ∧
      CallOutputs.roles span.failure? = failureRoles callee.signature results bound do
    throw "logical call result arity"
  let ctx ← read
  let plan := InvocationPlan.mk callee.written (frame.signature.applied (callee.symbol ctx)) (callee.workerSignature ctx frame.signature.frame)
    supplied results span.failure? span.span.1 span.span.2
  modify fun s => {s with program := {s.program with calls := s.program.calls.push plan}}
  return results.results

def Callee.bind (callee : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String := none) (edge : Option Core.Check.Continuation := none) : Read (List String) := do
  let (supplied,frame) ← callee.prepare given dest expected edge
  callee.dispatch supplied.val frame dest.isSome edge

private def relayPlan (site : Site) (target owner slot : String) (state : List String) (at_ : String)
    (source : Option {r : EditCall.Relay // r.written.toSite = site ∧ r.at owner slot} := none)
    (verb := "edit.call") :
    Core.Result EditCall.Plan :=
  let places := EditCall.places state
  if h : ∀ x ∈ places, x ≠ ".." then
    let op : Operation := ⟨.primitive,site.token verb,target :: owner :: slot :: state,none,none,none,[]⟩
    .ok ⟨site,op,target,target,owner,slot,state,rfl,⟨[],{},places,places,.explicit h,[]⟩,{},at_,source,none⟩
  else .error "unexpanded resident forwarding"

private def EditCall.Relay.command (r : EditCall.Relay) (child : Option EditCall.Plan)
    (edge : Core.Check.Continuation) : Command :=
  match child with
  | none => .effect "call" (r.target :: r.layout.arguments) edge
  | some p => .effect "edit.call" p.request edge

/-- Each row either invokes the authored callee or edits its child
    through another checked resident adapter. Both exits propagate. -/
def EditCall.Relay.program (r : EditCall.Relay) (scope : List Nat)
    (child : Option EditCall.Plan) (grants : Array (List String)) : Program :=
  let site := r.written.toSite
  let refused := "(ordinary refusal)"
  let editors := child.toArray
  let stages := grants.map fun args => (site,Command.effect "call" args (.otherwise refused))
  {origin := .relay r,scopePath := scope,editors,locals := r.layout.locals,commands := stages ++ editors.map (fun p => (site,.label p.key)) ++ #[
    (site,r.command child (.otherwise refused)),
    (site,.finish true),(site,.label refused),(site,.finish false)]}

private def EditCall.Relay.worker (r : EditCall.Relay) (inner? : Option String) : Read String := do
  let nested (r : EditCall.Relay) : Read (Option EditCall.Plan) := inner?.mapM fun target => do
    let owner :: index :: state := r.layout.arguments | throw "missing nested edit operands"
    liftM (relayPlan r.written.toSite target owner index state "(child edit)")
  let child ← nested r
  let stages ← r.layout.grants.mapM fun (types,args) => do
    return (← siblingCallee r.written.toSite types).target.text :: args
  let suffix := "call_" ++ toString (← get).helperCount
  let (w,created) ← intern .exchange suffix r.layout.identity r.layout.shared
  -- Key the worker by its written markers, then read the members
  -- in the lexical scope of the generated worker.
  let (r,child) ← if Frontend.Layouts.grouped r.callee.frame then do
      let ctx ← read
      let file := ctx.source.declaration.header.file.getD ""
      let scope ← liftM (ctx.source.layouts.scope file)
      let expand := fun (sig : Vive.Source.Signature) =>
        Frontend.Layouts.groups scope.toIndex file ⟨w.declaration,sig.bindFrames scope.names,false⟩
      let (callee,_) ← liftM (expand r.callee.frame)
      let (worker,file?) ← liftM (expand r.signature)
      let roles := worker.frame.protectedSlots.map Prod.fst
      let arguments ← liftM (Frontend.Layouts.bindArguments {scope with roles} file? r.layout.arguments)
      let expanded := {r with callee := {r.callee with frame := callee.frame},
                              layout := {r.layout with slots := worker.frame.formals,arguments}}
      pure (expanded,← nested expanded)
    else pure (r,child)
  let s ← get
  let program := r.program s.program.scopePath child stages
  if created then set {s with workers := s.workers.push (w.declaration,program)}
  else
    -- Check the reused body independently of the generated name.
    let body (p : Program) :=
      ((p.origin.signature default).render,p.locals,p.commands.map (·.2.instruction.words))
    unless s.workers.any (fun (name,p) => name == w.declaration && body p == body program) do
      throw "different reused resident editor"
  return w.target

def Arguments.dispatch (args : Arguments) (site : Surface.Site) (edge : Core.Check.Continuation)
    (enter : Core.Check.Continuation → Read Unit) (success? : Option (Read Unit) := none) : Read Unit := do
  let some steps := args.onRefusal | return ← enter edge
  let keep := markOf (← get).scope.rescue.closing
  let captured := steps.takeWhile (·.id != keep)
  if captured.isEmpty && success?.isNone then return ← enter edge
  let enter := fun e => args.invoke (enter e)
  let refused := fun no => (Rescue.mk (some no) captured).route
  let branch := fun yes no => do
    let err ← refused no
    if success?.isSome || captured.any (·.onSuccess) then
      let ready ← label
      enter (.branch ready err)
      mark site ready
      success?.getD (releaseInputs captured)
      goto site yes
    else enter (.branch yes err)
  match edge with
  | .branch yes no => return ← branch yes no
  | .target both => return ← branch both both
  | .otherwise no => enter (.otherwise (← refused no))
  | _ => enter edge
  releaseInputs captured

def captureWord (site : Site) (src : String) (reuse? : Option Nat := none) : Read String := do
  let dst ← Surface.Frame.handlerSlot (← get).wordTemps reuse? temporary fun slot =>
    modify fun s => {s with wordTemps := s.wordTemps.push slot}
  effect site "set" [dst,src]
  return dst

def Callee.prepareResident (callee : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String) (edge : Option Core.Check.Continuation) (outputs? : Option Bindings := none) :
    Read (Arguments × CallFrame × EditCall.Plan) := do
  let declared := (← get).newlyDeclared
  let separate := edge.any (fun route => !(route matches .propagate)) || !callee.signature.retainsOnRefusal
  let args := (← callee.evaluate given true (resultHints dest expected) separate (complete := outputs?.isSome)).val
  let ctx ← read
  let site := callee.written.toSite
  let grants := (outputs?.getD []).filterMap fun (_,arg) => if arg.startsWith "@" then some arg else none
  let lexical? := ctx.localCalls[callee.target.text]?
  let worker := lexical?.elim callee.target.text (·.target)
  let captures := (lexical?.map (·.actuals)).getD []
  for (place,mode) in captures do request place mode
  let prepare := fun hints => do
    let some outputs := outputs?
      | CallFrame.prepare site callee args.row dest expected declared hints edge.isSome
    let sig ← instanceFor callee.signature (.ofList args.row) (dest.getD []) expected hints true
    let frame ← CallFrame.physical site {callee with signature := sig} args.row outputs
    -- The generated worker declares the whole protocol, even with inferred grants.
    return {frame with signature := sig}
  let lifted := fun (frame : CallFrame) => lexical?.elim frame.signature fun l => {frame.signature with frame := l.frame}
  let operands := fun (frame : CallFrame) (windows : Bindings) (skip : Nat) =>
    (frame.signature.storageRoles.drop skip).map fun
      | .slot f => (windows.lookup f.name).getD (frame.slot f)
      | field =>
        let key := Surface.Frame.frameKey field
        (outputs?.bind (·.lookup key)).getD key
  if let some child := args.child? then
    let (verb,arity,coordinates) := child.layout
    let children := callee.signature.inputs.take arity
    let first := args.inputs.head!
    let hint := (← typeOf first.actual).bind ctx.calls.residentType?
    let hints := hint.toList.flatMap fun elem => children.map fun f => (f.name,"mutslice<" ++ elem ++ ">")
    let frame ← prepare hints
    let windows := (args.inputs.drop arity).filterMap fun x => x.bounds?.map (x.formal,·)
    let state := operands frame windows arity ++ captures.map Prod.fst
    if !(← get).uses.outer.isEmpty && state.any (Source.hasMarker · '%') then
      ctx.requestCall (lifted frame) arity state
    let outer := (← get).uses.outer
    let cuts ← coordinates.mapM fun src =>
      if src.toNat?.isNone && (state.contains src || ctx.calls.groupCoordinate ctx.writtenEntry outer state src) then
        captureWord site src else pure src
    let key ← checkpoint site
    let plan ← liftM (relayPlan site (frame.signature.applied worker) first.actual cuts.head! (cuts.tail ++ state ++ grants) key (verb := verb))
    return (args,frame,plan)
  let paths := EditCall.paths args
  let selections := EditCall.selections args
  match first : selections.head? with
  | none => throw "missing indexed edit"
  | some (field,path) =>
    let owner := args.scope.names.place path.parent.receiver
    let cuts := EditCall.windows args
    let hints ← selections.mapM fun (key,_) => do
      let some (element,fields) := args.residents.findSome? (fun r => (r.paths.lookup key).map (r.elem,·))
        | throw "missing resident field"
      let ty ← liftM (args.scope.shapes.project element fields)
      return (key,cuts.input ctx.calls key ty ((paths.lookup key).isSome))
    let frame ← prepare hints
    let c := lifted frame
    unless c.preflightRefusal && c.inputs.all (fun f => (paths.lookup f.name).isNone || c.captureMode f == .edit) do
      throw "unsupported resident call frame"
    let ranges := args.inputs.filterMap fun x => x.bounds?.map (x.formal,·)
    let actuals := operands frame ranges 0 ++ captures.map Prod.fst
    let target := c.applied worker
    let some (c,layout) := Surface.Frame.ResidentCall.layout? args.residents cuts args.scope.shapes
        args.scope.names.place ctx.calls ctx.source.signature target c actuals
      | throw "missing resident call layout"
    discard <| liftM (Grants.Partition.editor args actuals c layout)
    if separate then
      for (a,n,stop) in layout.limits cuts do
        let bound ← if a == "0" then pure n else arithmetic (site.token "+%") a n none
        effect site "le" [bound,stop] .propagate
    if !(← get).uses.outer.isEmpty && layout.state.any (Source.hasMarker · '%') then
      ctx.requestCall {c with frame := layout.outer.signature c} 1 layout.state
    let relay := fun columns => EditCall.Relay.mk callee.written target c args columns
    let mut target? := none
    for columns in layout.inner do target? := some (← (relay columns).worker target?)
    let r := relay layout.outer
    let target ← r.worker target?
    let slot := (args.row.lookup field).get!
    let at_ ← checkpoint site
    let plan ← if edit : EditCall.EditedRow args owner slot then
        liftM (relayPlan site target owner slot (layout.state ++ grants) at_ (some ⟨r,rfl,_,first,⟨rfl,rfl⟩,edit⟩))
      else throw "no edit of the first resident"
    return (args,frame,plan)

/-- Keep literals in the lexical plan. At the dispatch, CallOperands
    checks the exact word in every register that supplies a literal. -/
def EditCall.Plan.dispatch (plan : EditCall.Plan) (edge : Core.Check.Continuation)
    (pair? : Option Core.ExclusiveSlices.PairKind) (reads : Nat → Bool := fun _ => true) : Read Unit := do
  let args ← Surface.Frame.handlerWords (@captureWord plan.site) reads (plan.index :: plan.state)
  let key ← checkpoint plan.site
  effect plan.site plan.op.target (plan.symbol :: plan.owner :: args) edge
  let plan := {plan with key}
  modify fun s => {s with program := match pair? with
    | none => {s.program with editors := s.program.editors.push plan}
    | some mode => {s.program with pairs := s.program.pairs.push ⟨plan,mode⟩}}

def EditCall.Plan.grant (plan : EditCall.Plan) (callee : Callable) (edge : Core.Check.Continuation) : Read Unit :=
  let pair := fun mode => plan.dispatch edge (some mode) (Surface.Frame.childReads plan.op.target callee)
  match plan.op.target with
  | "window.call" => pair .window
  | "split.call" => pair .split
  | "ranges.call" => pair .ranges
  | _ => plan.dispatch edge none (fun i => plan.relay?.any fun r => r.val.layout.reads i)

def Callee.resident (callee : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String) (edge : Option Core.Check.Continuation := none)
    (outputs? : Option Bindings := none) : Read (List String) := do
  let (args,frame,plan) ← callee.prepareResident given dest expected edge outputs?
  if let some direct := edge then
    args.dispatch plan.site direct (plan.grant frame.signature)
    return []
  args.invoke (plan.grant frame.signature .propagate)
  return (← frame.accepted plan.site args).results

def residentOperand (x : Input) : Read Bool :=
  return x.residentWindow?.isSome || (← x.resident?).isSome

def Callee.selectsResident (c : Callee) (given : List Input) : Read Bool := do
  let direct := c.caller.fieldNames.isEmpty && c.receiver.isNone &&
    !(given.any (fun arg => (Surface.Frame.operandRange? arg.term).isSome))
  let actuals := if direct then given
    else ((c.arguments given).toOption.map BoundInputs.actuals).getD given
  if actuals.head?.any (·.window?.isSome) then
    let child := Surface.Frame.Callables.InputViews.child {calls := (← read).calls}
    if (c.signature.inputs.head?.bind (·.type)).any child then return true
  actuals.anyM residentOperand

def Callee.apply (c : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String := none) : Read (List String) := do
  let selected ← c.selectsResident given
  let values ← if selected then c.resident given dest expected else c.bind given dest expected
  let [src] := values | return values
  let dst ← match dest with
    | none => pure none
    | some [.place n] => pure (some n)
    | some [.binding key _] => pure (some ((← get).scope.names.place key))
    | _ => return values
  let ctx ← read
  let some (target,conversion) ← c.signature.resultConversion?
      ctx.source.environment.shapes ctx.calls.storageType? typeOf src dst expected | return values
  let out ← result dst target
  match conversion with
  | .integer r => readInteger c.target.toSite out src r
  | .requiresCast _ => throw "call result requires a checked conversion"
  return [out]

def Callee.publishLoans (c : Callee) (types : List String) (given : List Input)
    (dest : Option (List Destination)) : Read (List String) := do
  let site := c.target.toSite
  if ← c.selectsResident given then
    return ← (← siblingCallee site types).resident given dest none
  let (s,frame) ← c.prepare given dest none none
  let sources := s.val.inputs.map NamedInput.slot
  if s.val.owners.isEmpty && s.val.inputs.all (·.bounds?.isNone) && Vive.allDistinct sources then
    for src in sources, out in frame.signature.frame.formals.filter (!·.live) do
      effect site "borrow.place" [frame.slot out,src]
    return (← frame.accepted site s.val).results
  (← siblingCallee site types).dispatch s.val frame dest.isSome

end Vive.Compiler.Correspondence.Framed
