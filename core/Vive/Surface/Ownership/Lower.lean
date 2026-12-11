-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Physical
import Vive.Surface.Lowering.Calls
import Vive.Surface.Provider.Emit

namespace Vive.Surface.Ownership
open Lowering Physical

private def guardPayload (s : Site) (ty : Ty) (vals : Array String) : Emit Unit := do
  if (coreType? (← read).types ty).isNone then Aggregate.guardValue guardScalar s ty vals

/-- The checker transfers a prefix of the live owners in stack order,
    independently of the order of the call's formals. -/
private def transferDuties (takes : String → Bool) : Emit Unit :=
  modify fun b => {b with owners := b.owners.dropWhile fun d => takes d.home}

private def removeDuty (place : String) : Emit Unit := transferDuties (· == place)

/-- Trap cleanup ignores the finalizer's result. Both exits consume the
    input and resume the enclosing cleanup directly. -/
private def terminal (s : Site) (ty : Ty) (place outer : String) : Emit Unit := do
  let c ← read
  let .named name := ty | problem s "S_RESOURCE" "expected a named resource for finalization"
  let some (some target) := c.types.resources[name]? | problem s "S_RESOURCE" "a pending duty has no implicit terminal"
  if let some p := c.providers[target]? then
    discard <| callFrame s p #[place] outer outer
    return
  if let some l := c.links[target]? then
    let mut actual := #[]
    for f in l.frame.formals do
      actual := actual.push (← if f.live then pure place else vacant (f.type.getD "word"))
    emitInvocation s l.name actual.toList (.branch outer outer)
    return
  problem s "S_CALL" s!"missing checked terminal '{target}'"

private partial def clean (s : Site) (ty : Ty) (place outer : String) : Emit Unit := do
  let env := (← read).types
  if env.isResource ty then
    terminal s ty place outer
  else
    let dispose := fun (fields : Array Field) => do
      let owners := fields.reverse.filter (fun f => (coreType? env f.ty).isSome)
      if owners.isEmpty then jump s outer
      for (field,i) in owners.zipIdx do
        let next ← if i+1 == owners.size then pure outer else fresh
        clean s field.ty field.places[0]! next
        if next != outer then mark s next
    if env.isRecord ty then
      dispose (← unpack s ty place)
    else
      for arm in ← destruct s ty place do
        mark s arm.label
        dispose arm.fields

private def track (s : Site) (ty : Ty) (home : String) (policy : Option FailurePolicy := none) : Emit Unit := do
  if (← read).types.isPending ty then
    modify fun b => {b with owners := {home, trap := none} :: b.owners}
    return
  let outer ← ownerRefusal s
  let cleanup ← fresh; let ready ← fresh
  jump s ready; mark s cleanup
  clean s ty home outer
  mark s ready
  let owner := {home, trap := some cleanup, onError := policy.map (ty,·)}
  modify fun b => {b with owners := owner :: b.owners}

private def bindOwner (n : Token) (ty : Ty) (home : String) (policy : Option FailurePolicy := none) : Emit Unit := do
  bind n {name := home, kind := .place, type := some ty}
  track n.toSite ty home policy

private def bindCopyable (n : Token) (ty : Ty) (places : Array String) : Emit Unit := do
  guardPayload n.toSite ty places
  if n.text == "_" then return
  let v := Value.ofOperands places (kindOf (← read).types ty)
  bind n {name := v.operand, tail := v.tail, kind := v.kind, type := some ty}

/-- Install every owner before a scalar range guard can trap, even when
    the scalar precedes an owner in the authored field order. -/
private def bindFields (s : Site) (names : Array Token) (fields : Array Field)
    (release : Array String := #[]) : Emit Unit := do
  let env := (← read).types
  let mut copyable := #[]
  for n in names, field in fields do
    if (coreType? env field.ty).isSome then bindOwner n field.ty field.places[0]!
    else copyable := copyable.push (n,field)
  for (n,field) in copyable do
    -- Check wildcards too. Only named words need to outlive the provider's output.
    let saved ← if n.text == "_" || release.isEmpty then pure field.places else
      field.places.mapM fun home => if release.contains home then copyWord n.toSite home else pure home
    bindCopyable n field.ty saved
  for home in release do emit s ["drop",home]

/-- Core consumes every field of pack/inject, including words. Copy word values
    into disposable places; an owning field transfers directly. -/
private def payload (s : Site) (ty : Ty) (v : Value) : Emit (Array String) := do
  if (coreType? (← read).types ty).isSome then return #[v.operand]
  guardPayload s ty v.operands
  v.operands.mapM (copyWord s)

/-- Copy only the requested metadata lanes. Unpacking is the operation
    that transfers ownership out of a record. -/
def metadataField? (eval : Expr → Emit Value) (base : Expr) (field : Token) : Emit (Option Value) := do
  let env := (← read).types
  let some ty ← typeOf? base | return none
  unless env.isRecord ty && env.ownerCount ty > 0 do return none
  let record ← eval base
  let mut offset := 0
  for (name,t) in env.fields ty do
    let count := Layout.carrierCount env t
    if name == field.text then
      let s := field.toSite
      let parent ← vacant ("ref<" ++ Layout.carrier env ty ++ ">")
      emit s ["ref.local",parent,record.operand]
      let mut values := #[]
      for i in [:count] do
        let child ← vacant "ref<word>"
        let output ← slot
        emit s ["ref.field",child,parent,"m" ++ toString (offset+i)]
        emit s ["ref.word",output,child]
        emit s ["drop",child]
        values := values.push output
      emit s ["drop",parent]
      guardPayload s t values
      return some (Value.ofOperands values (kindOf env t))
    offset := offset + count
  return none

private def inject (s : Site) (tag : String) (fields : Array String) (dst : String) : Emit Unit :=
  emit s (["inject",dst,tag] ++ fields.toList)

private def transferArgs (sym : String) (values : Array Value) : Emit Unit := do
  if let some sig := (← read).types.signatures[sym]? then
    let moved := (sig.modes.zip values).filterMap fun (mode,v) => if mode == .take then some v.operand else none
    transferDuties (moved.contains ·)

private def sourceCall (s : Site) (sym : String) (values : Array Value) (ty : Ty)
    (windows : Array CallWindow := #[]) : Emit Value := do
  let c ← read
  openWindows s windows
  transferArgs sym values
  if let some p := c.providers[sym]? then
    if p.resident.isSome then problem s "S_RESOURCE" "a resident producer requires its certified lexical match"
    let yes ← fresh; let no ← fresh
    let (homes,opened) ← callFrame s p (values.flatMap (·.operands)) yes no
    let resume := fun (label : String) => do
      mark s label
      for view in opened.reverse do emit s ["drop",view]
      closeWindows s windows
    if let some st := p.stored then
      resume no; jump s (← refusal)
      resume yes
      return ← storedResult s st homes[st.slot]! ty
    let storage := coreType? c.types ty
    let outputs ← match storage with
      | some name => pure #[← vacant name]
      | none => (Array.range (c.types.width ty)).mapM fun _ => slot
    let done_ ← fresh
    let publish := fun (arm : Arm) => do
      resume arm.label
      if storage.isSome then
        let mut payload := #[]
        for field in arm.fields do
          let places ← if (coreType? c.types field.ty).isSome then pure field.places else field.places.mapM (copyWord s)
          payload := payload ++ places
        inject s arm.tag payload outputs[0]!
      else
        for field in arm.fields do guardPayload s field.ty field.places
        let actual := arm.fields.flatMap (·.places)
        moveTo s outputs[0]! (toString arm.ordinal)
        for i in [1:outputs.size] do moveTo s outputs[i]! (actual[i-1]?.getD "0")
      for home in arm.release do emit s ["drop",home]
    let (ok,err) := providerArms c.types ty p homes yes no
    publish ok; jump s done_
    publish err; mark s done_
    return Value.ofOperands outputs (if storage.isSome then .place else kindOf c.types ty)
  let some l := c.links[sym]? | problem s "S_CALL" s!"missing checked owner call '{sym}'"
  let mut actuals := values
  let mut opened := windows.map (·.child)
  for i in l.ownerViews do
    let ty := c.types.signatures[sym]!.params[i]!.2
    let (view,localView) ← parentView s values[i]!.operand ("ref<" ++ Layout.carrier c.types ty ++ ">")
    actuals := actuals.set! i {operand := view, kind := .place}
    if localView then opened := opened.push view
  let result ← invoke s l (actuals.flatMap (·.operands)) ty none opened
  return if (coreType? c.types ty).isSome then {result with kind := .place} else result

/-- Named inputs already have their lexical cleanup. A taking expression
    needs a temporary until its siblings have been evaluated. -/
private def argument (eval : Expr → Emit Value) (n : Token) (index : Nat)
    (arg : Expr) (formal : Ty) (taking : Bool) : Emit Value := do
  let c ← read
  let temporary := taking && (coreType? c.types formal).isSome && !(arg matches .name _)
  if !temporary then return ← eval arg
  let some d := c.ownerOperands[n.toSite.key]?.bind (fun ds => ds[index]?.join)
    | problem arg.site "S_RESOURCE" "owning actual lacks its checked custody plan"
  let some info := c.fn.bind (fun f => f.exprs[arg.site.key]?)
    | problem arg.site "S_RESOURCE" "owning operand type is missing"
  unless d.identity == (n.toSite.key,index) && d.source.key == arg.site.key &&
      formal == d.ty && info.type == d.ty && info.call == d.producer do
    problem arg.site "S_RESOURCE" "checked owning operand plan does not match this call"
  let value ← eval arg
  track arg.site d.ty value.operand
  return value

/-- Pack and inject transfer their inputs only after every argument has
    been evaluated and every copyable field has its disposable words. -/
private def constructorFields (eval : Expr → Emit Value) (n : Token) (args : Array Expr)
    (fields : Array Ty) : Emit (Array String) := do
  let env := (← read).types
  let mut outputs := #[]
  let mut owners := #[]
  for (arg,i) in args.zipIdx, ty in fields do
    let v ← argument eval n i arg ty true
    outputs := outputs ++ (← payload arg.site ty v)
    if (coreType? env ty).isSome then owners := owners.push v.operand
  transferDuties (owners.contains ·)
  return outputs

def emitCall? (eval : Expr → Emit Value) (n : Token) (args : Array Expr) (info : ExprInfo) : Emit (Option Value) := do
  let c ← read
  let ty := info.type
  let resolution := info.call
  if let some (.procedure sym) := resolution then
    if let some sig := c.types.signatures[sym]? then
      if (coreType? c.types sig.result).isSome || sig.params.any (fun p => (coreType? c.types p.2).isSome) then
        let mut values := #[]
        let mut windows := #[]
        for (arg,i) in args.zipIdx do
          let formal := sig.params[i]!.2
          if let .view access := formal then
            let carrier := match access with
              | .words => Core.Ty.span | .bytes => .bytes | .mutableBytes => .mutbytes
            let (home,window) ← borrowArgument eval arg carrier
            values := values.push {operand := home,kind := .place}
            if let some w := window then windows := windows.push w
            continue
          let taking := sig.modes[i]? == some .take
          let value ← argument eval n i arg formal taking
          values := values.push value
        return some (← sourceCall n.toSite sym values ty windows)
  let some storage := coreType? c.types ty | return none
  let dst ← vacant storage
  match resolution with
  | some (.record _) =>
    let fields ← constructorFields eval n args ((c.types.fields ty).map (·.2))
    emit n.toSite (["pack",dst] ++ fields.toList)
  | some (.alternative _ ordinal) =>
    let (tag,types) := (c.types.alternatives ty)[ordinal]!
    inject n.toSite tag (← constructorFields eval n args types) dst
  | _ => return none
  return some {operand := dst,kind := .place}

/-- A split provider already branches and supplies the fields of each alternative.
    Consume those edges directly for an immediate match. A first-class or stored
    variant keeps its normal representation and uses Core's consuming match. -/
private def openMatch (eval : Expr → Emit Value) (site : Site) (expr : Expr) (ty : Ty) :
    Emit (Array Arm) := do
  let c ← read
  if let .call name args := expr then
    if let some p := c.providers[name.text]? then
      if p.stored.isNone && p.ownerViews.isEmpty && !p.formals.any (·.ty.isMemoryView) &&
          !c.ownerOperands.contains name.toSite.key then
        let values ← args.mapM eval
        transferArgs name.text values
        let yes ← fresh; let no ← fresh
        let (homes,_) ← callFrame expr.site p (values.flatMap (·.operands)) yes no
        let (ok,err) := providerArms c.types ty p homes yes no
        return #[ok,err]
  let source ← eval expr
  removeDuty source.operand
  destruct site ty source.operand

private def matchOwner (eval : Expr → Emit Value) (block : Array Stmt → Emit Bool)
    (site : Site) (expr : Expr) (ty : Ty) (arms : Array (Token × Array Token × Array Stmt)) : Emit Bool := do
  let cases ← openMatch eval site expr ty
  let base ← get
  let done_ ← fresh
  let mut falls := false
  let mut next := base.toCleanup
  for (tag,names,stmts) in arms do
    let some arm := cases.find? (·.tag == tag.text)
      | problem tag.toSite "S_MATCH" s!"unknown owning alternative '{tag.text}'"
    mark tag.toSite arm.label
    modify fun b => {b with toCleanup := base.toCleanup, bounds := base.bounds}
    let alive ← withScope do
      bindFields tag.toSite names arm.fields arm.release
      block stmts
    if alive then
      falls := true; next := (← get).toCleanup; jump tag.toSite done_
  if falls then mark site done_
  modify fun b => {b with toCleanup := next, bounds := base.bounds.afterWrite}
  return falls

/-- Check ignored payloads on the failing edges. Only the selected
    alternative can own values, which stay live in the enclosing scope. -/
private def bindAlternative (eval : Expr → Emit Value) (block : Array Stmt → Emit Bool)
    (tag : Token) (names : Array Token) (expr : Expr) (ty : Ty) (failure : Array Stmt) : Emit Unit := do
  let cases ← openMatch eval tag.toSite expr ty
  let some selected := cases.find? (·.tag == tag.text)
    | problem tag.toSite "S_MATCH" s!"unknown owning alternative '{tag.text}'"
  let bounds := (← get).bounds
  let common ← if cases.size > 2 then some <$> fresh else pure none
  for arm in cases do
    if arm.tag == tag.text then continue
    mark tag.toSite arm.label
    bindFields tag.toSite (Array.replicate arm.fields.size {tag with text := "_"}) arm.fields arm.release
    if let some label := common then
      jump tag.toSite label
      modify fun b => {b with bounds}
  if let some label := common then mark tag.toSite label
  discard <| withScope (block failure)
  modify fun b => {b with bounds}
  mark tag.toSite selected.label
  bindFields tag.toSite names selected.fields selected.release

/-- A certified lexical arm retains the provider adapter until its resident
    has ended. Intrinsic drops precede every parent trap cleanup. -/
private def matchResident (eval : Expr -> Emit Value) (block : Array Stmt -> Emit Bool)
    (site : Site) (expr : Expr) (p : Provider.CallPlan) (loan : Provider.ResidentPlan)
    (arms : Array (Prod Token (Prod (Array Token) (Array Stmt)))) : Emit Bool := do
  let c <- read
  let .call target args := expr | problem site "S_RESOURCE" "resident match requires its direct producer"
  let some fn := c.fn | problem site "S_RESOURCE" "resident match requires checked ownership"
  let some fact := fn.residentSites[expr.site.key]? | problem site "S_RESOURCE" "resident match lacks its ownership certificate"
  let some registered := c.types.residents[loan.role]? | problem site "S_RESOURCE" "resident role is unregistered"
  let some (.name parent) := args[loan.parentInput]? | problem site "S_RESOURCE" "resident parent must be named"
  unless fact.producer == target.text && fact.role == loan.role &&
      c.types.residentProducers[target.text]? == some loan.role &&
      registered.parentInput == loan.parentInput &&
      (fn.origins[parent.toSite.key]?).any (fun t => t.toSite.key == fact.parent) do
    problem site "S_RESOURCE" "resident ownership certificate differs from the call"
  let .result (.named role) err := (fn.exprs[expr.site.key]?).map (·.type) |>.getD (.named "")
    | problem site "S_RESOURCE" "resident call result differs"
  unless role == loan.role && p.ownerViews == #[loan.reference] do
    problem site "S_RESOURCE" "resident physical reference mapping differs"
  let values <- args.mapM eval
  let yes <- fresh
  let no <- fresh
  let (homes,opened) ← callFrame expr.site p (values.flatMap (·.operands)) yes no
  let adapter := homes[loan.reference]!
  let resident := homes[loan.output]!
  let base <- get
  let done_ <- fresh
  let some (_,names,body) := arms.find? (fun (tag,_,_) => tag.text == "Ok")
    | problem site "S_MATCH" "resident match lacks success"
  let #[name] := names | problem site "S_MATCH" "resident success requires one lexical binder"
  unless fact.binder == name.toSite.key do problem name.toSite "S_RESOURCE" "resident binder certificate differs"
  mark site yes
  let exitContext : ResidentExit := {
    fact, resident, parent := values[loan.parentInput]!.operand, adapter,
    releaseAdapter := !opened.isEmpty, site, loop := c.loops }
  let alive <- withReader (fun context => {context with residentExits := exitContext :: context.residentExits}) <| withScope do
    bind name {name := resident,kind := .place,immutable := true,type := some (.named role)}
    block body
  if alive then
    emit site ["drop",resident]
    if exitContext.releaseAdapter then emit site ["drop",adapter]
    jump site done_
  let success := (← get).toCleanup
  modify fun b => {b with toCleanup := base.toCleanup,bounds := base.bounds.afterWrite}
  mark site no
  if exitContext.releaseAdapter then emit site ["drop",adapter]
  let some (_,errors,body) := arms.find? (fun (tag,_,_) => tag.text == "Err")
    | problem site "S_MATCH" "resident match lacks refusal"
  let some refused := p.err.singleton | problem site "S_LIBRARY" "resident refusal requires a singleton"
  let refusedFalls <- withScope do
    for name in errors do bindCopyable name err #[toString refused]
    block body
  let falls := alive || refusedFalls
  if falls then mark site done_
  modify fun b => {b with toCleanup := if alive then success else b.toCleanup, bounds := base.bounds.afterWrite}
  return falls

/-- Close loans in reverse acquisition order. A loop transfer closes only
    loans acquired inside its destination loop. -/
private def closeResidents (s : Site) (transfer := false) : Emit Unit := do
  let c ← read
  for loan in c.residentExits do
    if transfer && loan.loop != c.loops then break
    emit s ["drop",loan.resident]
    if loan.releaseAdapter then emit s ["drop",loan.adapter]

/-- Settle only the owners explicitly marked by a using scope, innermost first.
    The carried error is updated only by a failing replacement terminal. -/
private def returnError (publish : Site → Value → Emit Unit) (s : Site) (error : Value) : Emit Unit := do
  let c ← read
  let b ← get
  let returnTy := c.fn.get!.result
  let .result _ errorTy := returnTy | problem s "S_RESULT" "missing error contract"
  let carry ← payload s errorTy error
  closeResidents s
  for owner in b.owners do
    let some (ty,policy) := owner.onError | continue
    let some finish := c.types.finalizer? ty | problem s "S_SCOPE" "scoped owner requires a terminal"
    let some sig := c.types.signatures[finish]? | problem s "S_SCOPE" "missing typed scoped terminal"
    let v ← withReader (fun context => {context with residentExits := []}) <|
      sourceCall s finish #[{operand := owner.home,kind := .place}] sig.result
    if policy == .replace then
      let keep ← fresh; let replace_ ← fresh
      emit s ["eq",v.operand,"0","->",keep,replace_]
      mark s replace_; Aggregate.assignWords s carry v.tail; mark s keep
  if let some physical := coreType? c.types returnTy then
    let result ← vacant physical
    inject s "Err" carry result
    publish s {operand := result,kind := .place}
  else
    let words := #["1"] ++ carry ++ Array.replicate (c.types.width returnTy - 1 - carry.size) "0"
    publish s (Value.ofOperands words)
  modify fun st => {st with toCleanup := b.toCleanup}

/-- Consume an owning Result. On refusal, returnError validates and
    copies the error before running the remaining marked finalizers. -/
private def openResult (publish : Site → Value → Emit Unit) (s : Site) (ty : Ty)
    (source : Value) : Emit (Array String) := do
  removeDuty source.operand
  let arms ← destruct s ty source.operand
  mark s arms[1]!.label
  returnError publish s (Value.ofOperands arms[1]!.fields[0]!.places)
  mark s arms[0]!.label
  return arms[0]!.fields[0]!.places

/-- Propagation is an expression edge. Use the cleanup stack left after the
    operand returns, including when its call took the innermost marked owner. -/
def propagate? (eval : Expr → Emit Value) (publish : Site → Value → Emit Unit)
    (tok : Token) (e : Expr) : Emit (Option Value) := do
  let c ← read
  let some ty@(.result good bad) ← typeOf? e | return none
  let s := tok.toSite
  if (coreType? c.types ty).isNone then
    if !(← get).toCleanup.hasScopes && c.residentExits.isEmpty &&
        (coreType? c.types c.fn.get!.result).isNone then return none
    let failed := fun (site : Site) (result : Value) =>
      returnError publish site (Value.ofOperands (result.tail.extract 0 (c.types.width bad)))
    return ← Aggregate.propagate? eval failed tok e
  let values ← openResult publish s ty (← eval e)
  guardPayload s good values
  return some (Value.ofOperands values (kindOf c.types good))

def emitStatement? (eval : Expr → Emit Value) (block : Array Stmt → Emit Bool)
    (publish : Site → Value → Emit Unit) (st : Stmt) : Emit (Option Bool) := do
  let c ← read
  match st with
  | .matchValue t e arms =>
    if let .call target _ := e then
      if let some p := c.providers[target.text]? then
        if let some loan := p.resident then
          return some (<- matchResident eval block t.toSite e p loan arms)
    let some ty <- typeOf? e | return none
    if (coreType? c.types ty).isSome then return some (← matchOwner eval block t.toSite e ty arms)
  | .patternBind tag names e failure =>
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      bindAlternative eval block tag names e ty failure
      return some true
  | .usingOwner policy n e =>
    let some resultTy@(.result good _) ← typeOf? e | problem n.toSite "S_SCOPE" "expected an acquisition Result"
    let owner ← openResult publish e.site resultTy (← eval e)
    bindOwner n good owner[0]! (FailurePolicy.ofString? policy.text)
    return some true
  | .bind n _ e =>
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      let source ← eval e
      if let .name _ := e then removeDuty source.operand
      bindOwner n ty source.operand
      return some true
  | .unpack t names e =>
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      let source ← eval e
      removeDuty source.operand
      bindFields t.toSite names (← unpack t.toSite ty source.operand)
      return some true
  | .transfer t => closeResidents t.toSite true
  | .ret s (some e) =>
    if (← get).toCleanup.hasScopes then
      if let .call tag #[arg] := e then
        if tag.tagName == "Err" then
          returnError publish s (← eval arg)
          return some false
    if let some loan := c.residentExits.head? then
      let some fn := c.fn | problem s "S_RESOURCE" "resident return requires checked metadata"
      let some proof := fn.residentReturns[s.key]?
        | problem s "S_RESOURCE" "resident return lacks its ownership certificate"
      unless proof.resident == loan.fact && proof.result == fn.result do
        problem s "S_RESOURCE" "resident return certificate differs from its lexical arm"
      let value <- eval e
      if (coreType? c.types fn.result).isSome then
        removeDuty value.operand
        closeResidents s
        publish s value
        return some false
      let copied ← value.operands.mapM (copyWord s)
      Aggregate.guardValue guardScalar s fn.result copied
      closeResidents s
      publish s (Value.ofOperands copied value.kind)
      return some false
    let some ty ← typeOf? e | return none
    if (coreType? c.types ty).isSome then
      let result ← eval e; removeDuty result.operand
      publish s result
      return some false
  | _ => pure ()
  return none

/-- A private taking helper owns its parameter from entry, including on a checked
    arithmetic or domain-conversion trap before its first explicit terminal. -/
def enter (site : Site) (fn : CheckedFunction) (layout : ProcedureLayout) : Emit Unit := do
  let c ← read
  if let some sig := c.types.signatures[fn.decl.name.text]? then
    for (_,ty) in fn.params, mode in sig.modes, places in layout.inputs do
      if mode == .take && (coreType? c.types ty).isSome then track site ty places[0]!

end Vive.Surface.Ownership
