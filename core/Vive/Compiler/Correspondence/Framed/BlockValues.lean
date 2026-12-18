-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Cases
import Vive.Compiler.Correspondence.Framed.Statements

/-! Interpret a value match in its enclosing scope. An exit uses the
    declared frame. A binding receives one place shared by all arms. -/
namespace Vive.Compiler.Correspondence.Framed

open Surface (Site Token)

private def exitValue (site : Site) (ok local_ : Bool) (values : Phrase) : Read Unit := do
  let head : Part := if ok then ⟨site.token "return", by simp [Site.token]⟩
    else ⟨site.token "fail", by simp [Site.token]⟩
  let ctx ← if local_ then syntaxContext else authoredContext
  match ← liftM (Statement.parse ctx (head :: values)) with
  | .returnValues _ es => logicalExit site ok es
  | .leave _ es => authoredExit site ok es
  | _ => throw "expected exit values"

private def closeYield (keep : Nat) : Read Unit := do
  let s ← get
  let some join := s.blockValue?.bind (·.join?) | return ← closeTo keep
  if join.homes.isEmpty then return ← closeTo keep
  join.close keep s.scope.closing (fun step => effect step.site step.words.head! step.words.tail) fun owner =>
    modify fun st => {st with blockValue? := st.blockValue?.map (Surface.Frame.BlockValue.held owner)}

private def deliver (site : Site) (es : Array Surface.Expr) (hint width : Option String := none) : Read Unit := do
  let some (.slots names places join keep inferred) := (← get).blockValue? | return
  let slots ← if names.size > 1 then
      List.toArray <$> tuple names.toList false es.toList places.toList inferred (match join.target with | .exit ok => some ok | _ => none)
    else do
      let e := es[0]!
      let dst ← if let some dst := places[0]?.join then pure dst else temporary (← hint.elim (initialHint e true) pure)
      discard <| yieldOperand dst e <| match width with
        | none => valueInto e dst
        | some ty => receiveNumber site ty (some dst) none fun n => discard (valueInto e n)
      pure #[dst]
  modify fun s => {s with blockValue? := s.blockValue?.map (Surface.Frame.BlockValue.yielded slots)}
  match join.target with
  | .exit ok => match (← get).editor? with
    | some editor => leaveEdit site editor ok slots.toList
    | none => logicalExit site ok []
  | .jump next => closeYield keep *> goto site next

private def inArm (arm : Surface.Frame.Delayed (Scope × Context)) (work : Read α) : Read α := do
  let {scope,pastLabel,..} ← get
  modify fun s => {s with scope := arm.scope.1, pastLabel := arm.pastLabel}
  let v ← withReader (fun _ => arm.scope.2) work
  modify fun s => {s with scope,pastLabel}
  return v

private def yieldOperands (ctx : Context) (s : Environment) : Surface.Frame.OperandContext Read :=
  {operandContext ctx s with valueType? := some (fun e => (term e).toInput.typeHint true)}

private def hintRow (arity : Nat) (es : Array Surface.Expr) (declared : Array (Option String) := #[]) : Read (Array Surface.Frame.YieldHint) := do
  let h := yieldOperands (← read) (← get)
  if arity > 1 && es.size == 1 then
    if let .awaitTask _ arg := es[0]! then
      return ← (← observation arg).results.toArray.mapM fun slot => do
        let ty? ← typeOf slot
        return {ty?,loan := some (ty?.any h.calls.reborrows)}
    if let some (token,args) := invocation es[0]! then
      if let some c ← callee? token args[0]? then
        return ← h.yieldHints c.signature args fun i => do return (← declared[i]?.join.mapM typeOf).join
  es.mapM fun e => h.yieldHint e (!declared.isEmpty)

private def finishArms : Read Unit := do
  let arms := (← get).delayed.reverse
  let some first := arms.head? | return
  let some (target@(.slots names places join _ inferred)) := (← get).blockValue? | return
  let scalar := !inferred && names.size < 2
  let width ← if !scalar then pure none else do
    (operandContext (← read) (← get)).yieldWidth? join.types fun predicate => do
      if !predicate && arms.all (·.singleInput) then return []
      arms.mapM fun a => inArm a do (yieldOperands (← read) (← get)).yieldNetwork? a.operands[0]! true
  let rows ← if scalar then pure [] else
    arms.mapM fun a => inArm a (hintRow names.size a.operands (if inferred then #[] else places))
  mark first.site first.edge
  let target ← if rows.isEmpty then pure target else (operandContext (← read) (← get)).yieldBindings target rows (temporary ·) typeOf label
  modify fun s => {s with blockValue? := some target}
  inArm first (deliver first.site first.operands none width)
  for a in arms.tail do inArm a do
    mark a.site a.edge
    deliver a.site a.operands none width

def yieldValue (site : Site) (values : Phrase) : Read Unit := do
  let some target := (← get).blockValue? | throw "yield outside a value block"
  if values.head?.any (·.val.text == "fail") then
    if target matches .resident then return ← exitValue site false true values.tail
    return ← decline site
  match target with
  | .resident =>
    let editor? := (← get).editor?
    exitValue site true true values
    modify fun s => {s with editor? := editor?.map (·.yielded s.editor?)}
  | .exit ok => exitValue site ok false values
  | .slots names places join _ inferred =>
    if let .exit ok := join.target then
      if values.isEmpty then return ← exitValue site ok false values
    let es ← if names.size > 1 then
        List.toArray <$> liftM (values.read (← syntaxContext) (tupleOperands names.toList))
      else do
        let e ← liftM (values.read (← syntaxContext) Surface.Frame.resultOperand)
        pure #[e]
    if names.size < 2 && (!inferred || (← get).delayed.isEmpty) then
      let current := (← places[0]?.join.mapM typeOf).join
      if let some (next,hint) ← (yieldOperands (← read) (← get)).readyYield? target current es[0]! then
        modify fun s => {s with blockValue? := some next}
        return ← deliver site es hint
    else if !inferred && (← get).delayed.isEmpty then
      if let some next ← (yieldOperands (← read) (← get)).readyRow? target es typeOf (hintRow names.size es) then
        modify fun s => {s with blockValue? := some next}
        return ← deliver site es
    let edge ← label
    let ctx ← read
    modify fun s => {s with delayed := ⟨edge,site,es,s.pastLabel,s.scope,ctx⟩ :: s.delayed}
    goto site edge

private def intoSlots (site : Site) (cases : Read Unit) (names : Array Token) (places : Array (Option String))
    (fresh : Bool) (exit? : Option Bool := none) : Read Unit := do
  let previous := (← get).blockValue?
  let join ← if let some ok := exit? then pure (Surface.Frame.YieldTarget.exit ok) else Surface.Frame.YieldTarget.jump <$> label
  let pending := (← get).delayed
  modify fun s => {s with blockValue? := some (.slots names places {target := join} (markOf s.scope.closing) places.isEmpty), delayed := []}
  cases
  finishArms
  modify fun s => {s with delayed := pending}
  let result := (← get).blockValue?
  if let some complete := result.bind (·.join?) then
    unless complete.literals.isEmpty do
      if let some (_,err) := (operandContext (← read) (← get)).outsidePeer? complete names.size then throw err
  if let .jump dest := join then mark site dest
  if let some {promotion? := some (domain,dst,src),target := .jump next,..} := result.bind (·.join?) then
    integerInto site (some domain) dst src
    mark site next
  modify fun s => {s with blockValue? := previous}
  for slot in ← liftM (Surface.Frame.BlockValue.owners result) do register site ["drop",slot]
  if fresh then
    let some (.slots _ slots ..) := result | throw "missing match result"
    if slots.isEmpty then throw "missing match result"
    for n in names, slot in slots do nameLocal n.text slot.get!

def matched (site : Site) (subject : Phrase) (arms : List Arm) : Read Unit := do
  let ts := subject.tokens.toArray
  let some i := Surface.Frame.Logical.Layout.Line.valueIndex? ts | return ← dispatch site subject arms
  let cases := dispatch ts[i]!.toSite (subject.drop (i+1)) arms true
  if i == 1 then
    if ts[0]!.text == "yield" then return ← cases
    let ok := ts[0]!.text == "return"
    let ctx ← read
    let s ← get
    if let some (names,places) ← (operandContext ctx s).exitSlots? ok ctx.source.body.logical s.editor? typeOf (temporary ·) then
      return ← intoSlots site cases (names.map (site.token ·)) places false (some ok)
    let previous := (← get).blockValue?
    modify fun s => {s with blockValue? := some (.exit (ts[0]!.text == "return"))}
    cases
    modify fun s => {s with blockValue? := previous}
    return
  let parser ← syntaxContext
  if i > 2 then
    if let .ok (names,fresh) := Phrase.read parser (subject.take i) Surface.Frame.tupleHead then
      if names.size > 1 then
        unless fresh do checkTuplePlaces names.toList
        let places ← if fresh then pure #[] else names.mapM tuplePlace
        return ← intoSlots site cases names places fresh
  if ts[i-1]!.text == "=" && (i > 2 || parser.fieldNames[ts[0]!.text]?.any (·.projected)) then
    let head := subject.take (i+1)
    match h : Statement.parse parser head with
    | .error e => throw e
    | .ok stmt =>
      let some w := WrittenStore.ofStatement parser head stmt h | throw "missing match destination"
      return ← write site w (some fun dst => intoSlots site cases #[] #[some dst] false)
  let (key,rest,ty,fresh) ← liftM (Phrase.read parser (subject.take i) Surface.Frame.matchDestination)
  unless fresh do return ← intoSlots site cases #[key] #[some (← writablePlace key.text)] false
  if let some raw := ty then
    let ty ← localType raw
    let dst ← temporary ty
    intoSlots site cases #[key] #[some dst] true
    shareInitial key dst ty rest
  else intoSlots site cases #[key] #[] true

end Vive.Compiler.Correspondence.Framed
