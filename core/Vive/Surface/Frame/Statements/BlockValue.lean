-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Statements.Match
import Vive.Surface.Frame.Statements.Bindings

/-! A value match borrows an exit or installs a destination and a join.
    Payload names cannot shadow the destination. A new binding becomes
    visible only after all arms have been elaborated. -/
namespace Vive.Surface.Frame.Statements

open Logical.Layout

def matchValueHead (c : Cursor) (binding : LocalHead) :=
  let op := if let .typed i := binding then i else c.pos+1
  Line.valueSource c.tokens (c.pos+1) || Line.valueSource c.tokens (op+1)

private def closeYield (keep : Nat) : Compile Unit := do
  let s ← get
  let some join := s.blockValue?.bind (·.join?) | return ← closeTo keep
  if join.homes.isEmpty then return ← closeTo keep
  join.close keep s.closing (fun step => emit step.site step.words) fun owner =>
    modify fun st => {st with blockValue? := st.blockValue?.map (BlockValue.held owner)}

private def deliver (site : Site) (es : Array Expr) (hint width : Option String := none) : Compile Unit := do
  let some (.slots names places join keep inferred) := (← get).blockValue? | return
  let slots ← if names.size > 1 then
      tupleResults (site.token "yield") es names false places inferred (match join.target with | .exit ok => some ok | _ => none)
    else do
      let value := es[0]!
      let dst ← if let some dst := places[0]?.join then pure dst else freshSlot (← hint.elim (initialHint value true) pure)
      yieldOperand dst value <| match width with
        | none => expressionTo dst value
        | some ty => discard <| Expressions.scalarResult site ty (some dst) none (fun n => expressionTo n value)
      pure #[dst]
  modify fun s => {s with blockValue? := s.blockValue?.map (BlockValue.yielded slots)}
  match join.target with
  | .exit ok => finishExit site ok slots.toList (← get).editor?
  | .jump next => closeYield keep *> Expressions.jump site next

private def inArm (arm : Delayed YieldScope) (work : Compile α) : Compile α := do
  let {toScope,cursor,logical,loop,retry,pastLabel,..} ← get
  let saved := arm.scope
  modify fun s => {s with toScope := saved.names, cursor := saved.cursor, logical.arithmetic.ambient := saved.ambient,
                          loop := saved.loop, retry := saved.retry, pastLabel := arm.pastLabel}
  let value ← work
  modify fun s => {s with toScope,cursor,logical,loop,retry,pastLabel}
  return value

private def hintRow (arity : Nat) (es : Array Expr) (declared : Array (Option String) := #[]) : Compile (Array YieldHint) := do
  let h := Expressions.computedOperands (← get)
  if arity > 1 && es.size == 1 then
    if let .awaitTask t arg := es[0]! then
      return ← (← Expressions.observation t arg).results.toArray.mapM fun slot => do
        let ty? ← placeType slot
        return {ty?,loan := some (ty?.any h.calls.reborrows)}
    if let some call ← expressionCall? es[0]! false then
      return ← h.yieldHints call.callee call.args fun i => do return (← declared[i]?.join.mapM placeType).join
  es.mapM fun e => h.yieldHint e (!declared.isEmpty)

private def finishArms : Compile Unit := do
  let arms := (← get).delayed.reverse
  let some first := arms.head? | return
  let some (target@(.slots names places join _ inferred)) := (← get).blockValue? | return
  let scalar := !inferred && names.size < 2
  let width ← if !scalar then pure none else do
    (Expressions.operandContext (← get)).yieldWidth? join.types fun predicate => do
      if !predicate && arms.all (·.singleInput) then return []
      arms.mapM fun a => inArm a do (Expressions.computedOperands (← get)).yieldNetwork? a.operands[0]! true
  let rows ← if scalar then pure [] else
    arms.mapM fun a => inArm a (hintRow names.size a.operands (if inferred then #[] else places))
  -- Allocate outputs after the label so the first call can use them directly.
  Expressions.mark first.site first.edge
  let target ← if rows.isEmpty then pure target else do
    letI := Expressions.operandLift (first.site.token "yield")
    (Expressions.operandContext (← get)).yieldBindings target rows freshSlot placeType freshLabel
  modify fun s => {s with blockValue? := some target}
  inArm first (deliver first.site first.operands none width)
  for a in arms.tail do inArm a do
    Expressions.mark a.site a.edge
    deliver a.site a.operands none width

def yieldValue (t : Token) : Compile Unit := do
  let some target := (← get).blockValue? | problem t "yield requires a value block"
  let refusal ← accept "fail"
  if refusal then
    if target matches .resident then return ← logicalExit (t.toSite.token "fail") true
    expect ";"
    return ← emitFailure t.toSite
  match target with
  | .resident =>
    let editor? := (← get).editor?
    logicalExit (t.toSite.token "return") true
    modify fun s => {s with editor? := editor?.map (·.yielded s.editor?)}
  | .exit ok => logicalExit (t.toSite.token (if ok then "return" else "fail"))
  | .slots names places join _ inferred =>
    if let .exit ok := join.target then
      if (← peek).text == ";" then return ← logicalExit (t.toSite.token (if ok then "return" else "fail"))
    let es ← if names.size > 1 then tupleTerms names else do
      let e ← syntaxP resultOperand
      expect ";"
      pure #[e]
    if names.size < 2 && (!inferred || (← get).delayed.isEmpty) then
      let current := (← places[0]?.join.mapM placeType).join
      if let some (next,hint) ← (Expressions.computedOperands (← get)).readyYield? target current es[0]! then
        modify fun s => {s with blockValue? := some next}
        return ← deliver t.toSite es hint
    else if !inferred && (← get).delayed.isEmpty then
      if let some next ← (Expressions.computedOperands (← get)).readyRow? target es placeType (hintRow names.size es) then
        modify fun s => {s with blockValue? := some next}
        return ← deliver t.toSite es
    let edge ← freshLabel
    modify fun s =>
      let scope : YieldScope := ⟨s.toScope,s.cursor,s.logical.arithmetic.ambient,s.loop,s.retry⟩
      {s with delayed := ⟨edge,t.toSite,es,s.pastLabel,scope⟩ :: s.delayed}
    Expressions.jump t.toSite edge

private def selected (block : Compile Unit) : Compile Unit := do
  let opening ← peek
  block
  if ← fallsThrough then problem opening "a value arm must yield a value or transfer control"

private def withTarget (target : BlockValue) (block : Compile Unit) : Compile (Option BlockValue) := do
  let outer := (← get).blockValue?
  let pending := (← get).delayed
  modify fun s => {s with blockValue? := some target, delayed := []}
  readMatch (← peek) (selected block) true
  finishArms
  modifyGet fun s => (s.blockValue?, {s with blockValue? := outer, delayed := pending})

private def intoSlots (site : Site) (block : Compile Unit) (names : Array Token) (places : Array (Option String))
    (fresh : Bool) (exit? : Option Bool := none) : Compile Unit := do
  let join ← if let some ok := exit? then pure (YieldTarget.exit ok) else YieldTarget.jump <$> freshLabel
  let result ← withTarget (.slots names places {target := join} (← get).mark places.isEmpty) block
  if let some complete := result.bind (·.join?) then
    unless complete.literals.isEmpty do
      if let some (t,err) := (Expressions.operandContext (← get)).outsidePeer? complete names.size then
        syntaxP <| Surface.parseError t "S_TYPE" err
  if let .jump dest := join then Expressions.mark site dest
  if let some {promotion? := some (domain,dst,src),target := .jump next,..} := result.bind (·.join?) then
    integerInto site (some domain) dst src
    Expressions.mark site next
  letI := Expressions.operandLift (site.token "match")
  for slot in ← liftM (BlockValue.owners result) do closeOnExit site ["drop",slot]
  if fresh then
    let some (.slots _ slots ..) := result | problem names[0]! "missing match result"
    if slots.isEmpty then problem names[0]! "no yielded value establishes the type of this binding"
    for n in names, slot in slots do nameStorage n slot.get!

def storeMatch (site : Site) (block : Compile Unit) (place : String) : Compile Unit :=
  intoSlots site block #[] #[some place] false

def tupleAssign (t : Token) (block : Compile Unit) : Compile Unit := do
  let (names,fresh) ← syntaxP tupleHead
  unless fresh do
    if let some (n,why) := tupleOverlap? names.toList (← get).path then problem n why
  let c := (← get).cursor
  unless Line.valueSource c.tokens c.pos do return ← discard (tupleValues names fresh)
  let places ← if fresh then pure #[] else names.mapM tuplePlace
  intoSlots t.toSite block names places fresh

def valueMatch (t : Token) (block : Compile Unit) : Compile Unit := do
  if Line.word (← get).cursor.tokens ((← get).cursor.pos+1) "match" then
    syntaxP takeKeyword
    if t.text == "yield" then
      if (← get).blockValue?.isNone then problem t "yield requires a value block"
      return ← readMatch (← peek) (selected block) true
    let ok := t.text == "return"
    let s ← get
    if let some (names,places) ← (Expressions.operandContext s).exitSlots? ok s.logical s.editor? placeType freshSlot then
      return ← intoSlots t.toSite block (names.map (t.toSite.token ·)) places false (some ok)
    discard <| withTarget (.exit ok) block
  else
    let (n,rest,ty,fresh) ← syntaxP matchDestination
    unless fresh do
      let dst ← writablePlace n
      return ← intoSlots t.toSite block #[n] #[some dst] false
    if let some raw := ty then
      let ty ← localType raw
      let dst ← freshSlot ty
      intoSlots t.toSite block #[n] #[some dst] true
      shareInitial n dst ty rest
    else intoSlots t.toSite block #[n] #[] true

end Vive.Surface.Frame.Statements
