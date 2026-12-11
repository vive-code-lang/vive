-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallInputs
import Vive.Surface.Frame.CallRole

/-! Calls have one ordered physical frame and two publication plans.
    On refusal an unbound fresh result is disposed. A bound result is
    published before the enclosing refusal handler resumes. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (Callable)

inductive Destination where
  | temporary
  | place (resolved : String)
  | word (resolved : String)
  | binding (key : String) (fresh : Bool)
  | forwarded (key : String)

def Destination.type? : Destination → Read (Option String)
  | .temporary => pure none
  | .place n | .word n => typeOf n
  | .binding key true => do return (← read).source.defaults.named[key]?
  | .forwarded key | .binding key false => do return (← nameType key) <|> (← read).source.defaults.named[key]?

private def resultHints (dest : Option (List Destination)) (expected : Option String) :=
  dest.elim (pure [expected]) (·.mapM Destination.type?)

def Destination.allocate (d : Destination) (ty : String) : Read String :=
  match d with
  | .temporary => do
    let slot ← Framed.temporary ty
    modify fun env => {env with newlyDeclared := slot :: env.newlyDeclared}
    return slot
  | .place n => pure n
  | .word n => do if ← fixed ty then Framed.temporary ty else pure n
  | .binding key true => introduce key ty
  | .forwarded key | .binding key false => ensure key ty

private def instanceFor (sig : Callable) (actual : Bindings) (dest : List Destination)
    (expected : Option String) (hints : Bindings) : Read Callable := do
  if sig.typeParams.isEmpty then return sig
  let inputs ← sig.inputs.filterMapM fun f => do
    let place := (actual.lookup f.name).get!
    let ty := hints.lookup f.name <|> (← typeOf place) <|> if place.front.isDigit then some "word" else none
    return ty.map (f, ·)
  let results ← (sig.successResults.zip dest).filterMapM fun (f, d) => do
    return (← d.type?).map (f, ·)
  liftM ((← read).calls.inferExpression sig (inputs ++ results).toArray expected)

structure CallFrame where
  signature : Callable
  inputs : Bindings
  vacant : Bindings
  destinations : Option Bindings

def CallFrame.slot (cs : CallFrame) (f : Source.Formal) :=
  ((if f.live then cs.inputs else cs.vacant).lookup f.name).get!

def CallFrame.row (cs : CallFrame) := cs.signature.frame.formals.map cs.slot

/-- The key at each occupied position selects its evaluated input.
    A vacant position uses the result storage with the same formal name. -/
theorem CallFrame.actual (cs : CallFrame) {i : Nat} (formal : cs.signature.frame.formals[i]? = some f)
    (found : (if f.live then cs.inputs else cs.vacant).lookup f.name = some place) :
    cs.row[i]? = some place := by
  simp [CallFrame.row, formal, CallFrame.slot, found]

private def prepare (site : Site) (sig : Callable) (inputs : Bindings) (outs : Option (List Destination))
    (expected : Option String) (declared : List String) (hints : Bindings := []) (physical := false) : Read CallFrame := do
  let callee ← instanceFor sig inputs (outs.getD []) expected hints
  let calls := (← read).calls
  let storage := fun (f : Source.Formal) =>
    calls.resultPlace ((f.type <|> callee.frame.resultType f.name).getD "word")
      (fun n => (inputs.lookup n).getD n)
  let start := (← get).program.locals.size
  let destinations ← outs.mapM fun places => do
    unless places.length = callee.successResults.length do throw "result binding arity"
    (callee.successResults.zip places).mapM fun (f, d) => do
      return (f.name, ← d.allocate (storage f).ty)
  let vacants := callee.frame.formals.filter (!·.live)
  let st ← get
  let ctx ← read
  let results := (destinations.getD []).map Prod.snd
  let freshTuple := !st.singleVisit && st.scope.rescue.target.isNone && st.scope.retry.isNone &&
    outs.any (fun ds => ds.all (· matches .forwarded _)) &&
    Surface.Frame.freshScalarTuple callee.successResults results (st.program.locals.size - start) (fun f => ctx.isScalar (storage f).ty)
  let reuse := if st.singleVisit then Surface.Frame.Callables.freshResults results declared st.newlyDeclared
    else ⟨fun _ => freshTuple⟩
  let fresh ← vacants.mapM fun f => do
    let place := storage f
    let env ← get
    let dst := (destinations.bind (·.lookup f.name)).filter fun n => physical || place.direct ||
      (reuse.get n && env.types[n]?.any (calls.inlineResult place.ty))
    let slot ← dst.elim (resultSlot site place.ty (scratch := outs.isNone)) fun n => do
      if freshTuple then beginResult site n place.ty
      pure n
    return (f.name, slot)
  return ⟨callee, inputs, fresh, destinations⟩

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

private structure Routes where
  span : String × String
  failure? : Option CallOutputs

private def CallFrame.invoke (cs : CallFrame) (t : Surface.Token) (inputs : List NamedInput)
    (edge : Core.Check.Continuation) : Read Routes := do
  let site := t.toSite
  let call : Core.Check.Continuation → Read (String × String) := fun route => do
    let first ← checkpoint site
    let ranges := inputs.filterMap fun x => x.bounds?.map (x.formal,·)
    let row := cs.signature.frame.formals.map fun arg => (ranges.lookup arg.name).getD (cs.slot arg)
    effect site "call" (t.text :: row) route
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
    | .release p => effect site (Surface.Frame.refusalDiscard (inputs.any (·.bounds?.isSome))) [p.place]
    | .send x => publishValue site x.held x.destination
  let last ← checkpoint site
  decline site
  mark site ready
  return ⟨span,some ⟨failed,refused,last⟩⟩

private def CallFrame.accepted (cs : CallFrame) (site : Site) : Read CallOutputs := do
  let first ← checkpoint site
  let saved ← cs.signature.successResults.mapM fun f => do
    let src := cs.slot f
    if !f.live then return src
    let dst ← resultSlot site ((← typeOf src).getD (f.type.getD "word"))
    effect site "move" [src, dst]
    return dst
  -- Keep the delivered value in its original type. The consumer's
  -- optional conversion comes after the call's last checkpoint.
  let mut direct := cs.destinations
  if let (some [(_,dst)], [src]) := (direct,saved) then
    let shapes := (← read).source.environment.shapes
    if (← cs.signature.resultConversion? shapes typeOf src (some dst) none).isSome then
      direct := none
  let results ← match direct,saved with
    | some destinations,_ => do
      let dst := destinations.map Prod.snd
      for (src,target) in saved.zip dst do publishValue site src target
      pure dst
    | none,_ => pure saved
  let last ← checkpoint site
  let row := ((cs.signature.successResults.zip saved).zip results).map fun ((f,h),dst) =>
    Issue.send ⟨f.name,h,dst⟩
  return ⟨row,first,last⟩

def Callee.symbol (callee : Callee) (ctx : Context) :=
  (ctx.localCalls[callee.target.text]?).elim callee.target.text (·.target)

def Callee.bind (callee : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String := none) (edge : Option Core.Check.Continuation := none) : Read (List String) := do
  let declared := (← get).newlyDeclared
  let supplied ← callee.evaluate given false (resultHints dest expected)
  let frame ← prepare callee.target.toSite callee.signature supplied.val.row dest expected declared [] edge.isSome
  let span ← supplied.val.invoke (frame.invoke callee.target supplied.val.inputs (edge.getD .propagate))
  let results ← frame.accepted callee.target.toSite
  unless results.names = callee.signature.successResults.map (·.name) ∧
      CallOutputs.roles span.failure? = failureRoles callee.signature results dest.isSome do
    throw "logical call result arity"
  let plan := InvocationPlan.mk callee.written (callee.symbol (← read)) frame.signature.frame supplied.val results span.failure? span.span.1 span.span.2
  modify fun s => {s with program := {s.program with calls := s.program.calls.push plan}}
  return results.results

/-- Each successful call binding records the original callee token,
    the symbol selected in its scope, the supplied arguments (including
    the receiver) and the exact expansion of positional forwarding. -/
theorem Callee.recorded {callee : Callee} (run : ((callee.bind given dest expected edge).run ctx).run start = .ok (value,done)) :
    ∃ site ∈ done.program.calls.toList, site.target = callee.written ∧ site.symbol = callee.symbol ctx ∧
      site.arguments.formals = callee.signature.inputs ∧ site.success.names = callee.signature.successResults.map (·.name) ∧
      CallOutputs.roles site.failure? = failureRoles callee.signature site.success dest.isSome ∧
      site.success.results = value ∧
      (callee.formals given).map (List.map Input.term) = .ok site.arguments.inferred ∧
      Forward argumentName ((callee.supplied given).map Input.term) site.arguments.inferred site.arguments.authored := by
  obtain ⟨⟨arg,at_⟩,_,rest⟩ := Core.Result.bind_ok run
  obtain ⟨⟨frame,prepared⟩,_,rest⟩ := Core.Result.bind_ok rest
  obtain ⟨⟨span,invoked⟩,_,rest⟩ := Core.Result.bind_ok rest
  obtain ⟨⟨results,accepted⟩,_,eq⟩ := Core.Result.bind_ok rest
  dsimp only at eq
  split at eq
  case isFalse => contradiction
  rename_i shape
  let plan := InvocationPlan.mk callee.written (callee.symbol ctx) frame.signature.frame arg.val results span.failure? span.span.1 span.span.2
  have record : done.program.calls = accepted.program.calls.push plan := by
    exact congrArg (fun p => p.2.program.calls) (Except.ok.inj eq).symm
  refine ⟨plan,by simp [record],rfl,rfl,arg.property.2.2,shape.1,shape.2,?_,arg.property.2.1,?_⟩
  · exact congrArg Prod.fst (Except.ok.inj eq)
  rw [←arg.property.1]
  exact arg.val.forwarded

private def relayPlan (site : Site) (target owner slot : String) (state : List String) (at_ : String)
    (source : Option {r : EditCall.Relay // r.written.toSite = site ∧ r.at owner slot} := none) :
    Core.Result EditCall.Plan :=
  if h : ∀ x ∈ state, x ≠ ".." then
    let op : Operation := ⟨.infer,"edit.call",target :: owner :: slot :: state,none⟩
    .ok ⟨site,op,target,target,owner,slot,state,rfl,⟨[],state,.explicit h⟩,{},at_,source⟩
  else .error "unexpanded resident forwarding"

private def EditCall.Relay.command (r : EditCall.Relay) (child : Option EditCall.Plan)
    (edge : Core.Check.Continuation) : Command :=
  match child with
  | none => .effect "call" (r.target :: r.arguments) edge
  | some p => .effect "edit.call" p.request edge

/-- Each row either invokes the authored callee or edits its child
    through another checked resident adapter. Both exits propagate. -/
def EditCall.Relay.program (r : EditCall.Relay) (scope : List Nat) (child : Option EditCall.Plan := none) : Program :=
  let site := r.written.toSite
  let refused := "(ordinary refusal)"
  let editors := child.toArray
  {origin := .relay r,scopePath := scope,editors,commands := editors.map (fun p => (site,.label p.key)) ++ #[
    (site,r.command child (.otherwise refused)),
    (site,.finish true),(site,.label refused),(site,.finish false)]}

private def EditCall.Relay.worker (r : EditCall.Relay) : Read String := do
  let child ← match _children : r.children with
    | [] => pure none
    | next :: rest => do
      let inner := {r with row := next.row,element := next.element,children := rest}
      let target ← inner.worker
      let owner := ".".intercalate (r.row :: next.fields)
      let state := (r.kept.map (·.name)) ++ r.cuts.operands.map Prod.fst ++ inner.indices
      some <$> liftM (relayPlan r.written.toSite target owner next.index state "(child edit)")
  let words := (r.command child .propagate).instruction.words
  let identity := "\n".intercalate (words ++ r.signature.formals.map (fun f => f.type.getD "word"))
  let suffix := "call_" ++ toString (← get).helperCount
  let whole := child.isNone && r.cuts.suffixes.isEmpty
  let moduleKey? := Surface.Frame.callEditorKey? (← read).calls r.target r.element r.arguments whole
  let (w,created) ← internAs .exchange suffix identity moduleKey?
  if created then
    modify fun s => {s with workers := s.workers.push (w.declaration,r.program s.program.scopePath child)}
  return w.target
termination_by r.children.length
decreasing_by simp_all

private def rowName (c : Callable) (stem : String) : String := Id.run do
  let mut key := stem
  for _ in c.frame.formals do
    unless c.frame.formals.any (fun f => f.name == key || f.name == key ++ "_index") do break
    key := key ++ "_"
  return key

def Arguments.testedEdge (args : Arguments) (edge : Core.Check.Continuation) : Read Core.Check.Continuation := do
  let .branch yes no := edge | return edge
  let some steps := args.onRefusal | return edge
  let keep := markOf (← get).scope.rescue.closing
  let route := Rescue.mk (some no) (steps.takeWhile (·.id != keep))
  return .branch yes (← route.route)

def Callee.resident (callee : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String) (edge : Option Core.Check.Continuation := none)
    (outputs? : Option Bindings := none) : Read (List String) := do
  let declared := (← get).newlyDeclared
  let dispatch? ← if edge.isSome && outputs?.isNone then some <$> label else pure none
  let args := (← callee.evaluate given true (resultHints dest expected) dispatch?).val
  let paths := EditCall.paths args
  match first : paths.head? with
  | none => throw "missing indexed edit"
  | some (field,path) =>
    let ctx ← read
    let owner := args.scope.names.place path.parent.receiver
    let some element := (← typeOf owner).bind ctx.calls.residentType? | throw "missing resident type"
    let root := rowName callee.signature "resident"
    let mut key := root
    let mut item := element
    let mut children := #[]
    for fields in path.parent.selectors.dropLast do
      let ty ← liftM (args.scope.shapes.project item fields)
      let some next := ctx.calls.residentType? ty | throw "missing resident type"
      key := rowName callee.signature (key ++ "_")
      item := next
      children := children.push (EditCall.Child.mk fields key item)
    let cuts := EditCall.windows args callee.signature
    let hints ← (EditCall.selections args).mapM fun (key,p) => do
      let ty ← liftM (args.scope.shapes.project item p.parent.selectors.getLast!)
      return (key,cuts.input ctx.calls key ty ((paths.lookup key).isSome))
    let dest ← if let some outputs := outputs? then do
      let targets ← callee.signature.successResults.mapM fun f => do
        if f.live then return Destination.place (args.row.lookup f.name).get!
        let some key := outputs.lookup f.name | throw "expected a result place"
        return Destination.binding key false
      pure (some targets)
    else pure dest
    let frame ← prepare callee.target.toSite callee.signature args.row dest expected declared hints edge.isSome
    let c := frame.signature
    unless c.preflightRefusal &&
        c.inputs.all (fun f => (paths.lookup f.name).isNone || c.mode f == .edit) &&
        !ctx.localCalls.contains callee.target.text do throw "unsupported resident call frame"
    let r : EditCall.Relay := ⟨callee.written,callee.target.text,c,args,root,element,children.toList⟩
    let target ← r.worker
    let site := callee.written.toSite
    let slot := (args.row.lookup field).get!
    let ranges := args.inputs.filterMap fun x => x.bounds?.map (x.formal,·)
    let state := (r.kept.map fun f => (ranges.lookup f.name).getD (frame.slot f)) ++
      r.cuts.operands.map Prod.snd ++ args.residentIndices.reverse
    if let some position := dispatch? then mark site position
    let at_ ← checkpoint site
    let plan ← liftM (relayPlan site target owner slot state at_ (some ⟨r,rfl,field,path,first,rfl,rfl⟩))
    let route ← args.testedEdge (edge.getD .propagate)
    args.invoke (effect site "edit.call" plan.request route)
    modify fun s => {s with program := {s.program with editors := s.program.editors.push plan}}
    if edge.isSome then return []
    return (← frame.accepted site).results

def residentOperand (x : Input) : Read Bool := return (← x.resident?).isSome

def Callee.apply (c : Callee) (given : List Input) (dest : Option (List Destination))
    (expected : Option String := none) : Read (List String) := do
  let actuals := if c.fieldNames.isEmpty && c.receiver.isNone then given
    else ((c.arguments given).toOption.map BoundInputs.actuals).getD given
  let selected ← actuals.anyM residentOperand
  let values ← if selected then c.resident given dest expected else c.bind given dest expected
  let [src] := values | return values
  let dst ← match dest with
    | none => pure none
    | some [.place n] => pure (some n)
    | some [.binding key _] => pure (some ((← get).scope.names.place key))
    | _ => return values
  let shapes := (← read).source.environment.shapes
  let some (target,conversion) ← c.signature.resultConversion? shapes typeOf src dst expected | return values
  let out ← result dst target
  match conversion with
  | .integer domain => integerInto c.target.toSite (some domain) out src
  | .boolWord => effect c.target.toSite "bool-word" [out, src]
  | .requiresCast _ => throw "call result requires a checked conversion"
  return [out]

end Vive.Compiler.Correspondence.Framed
