-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.PlaceBinding
import Vive.Surface.Frame.Expressions.Calls
import Vive.Surface.Frame.Expressions.Value
import Vive.Surface.Frame.Logical.Updates

/-! Entry points for lowering framed expressions and calls. -/

namespace Vive.Surface.Frame

namespace Expressions

mutual
  private partial def value (e : Expr) (dest expected : Option String) : Compile String :=
    Evaluator.lowerValue ⟨value,callResults⟩ e dest expected

  private partial def callResults (call : ResolvedCall) (dests : Option (Array Destination))
      (expected : Option String) (test? : Option TestedCall) : Compile (Array String) :=
    Evaluator.lowerCall ⟨value,callResults⟩ call dests expected test?
end

def evaluator : Evaluator := ⟨value,callResults⟩

end Expressions

open Expressions

def prepareSelection (e : Expr) := evaluator.prepareSelection e

/-- Call results retain their physical slots even when the caller
    discards a result or delays introducing a name until a join. -/
def bindCall? (targets : Array Destination) (expr : Expr) (scalarPrefix := false) (yielding := false) :
    Compile (Option (Array String)) := do
  let yieldRow := fun roles (invoke : Array Destination → Compile (Array String)) => do
    letI := operandLift (expr.site.token "yield")
    (operandContext (← get)).yieldRow? (← get).blockValue? roles placeType freshSlot
      (fun slots => invoke (slots.map (·.elim .temporary .place)))
      (readInteger expr.site) (publishResult expr.site)
  if let .awaitTask t arg := expr then
    let obs ← observation t arg
    if scalarPrefix && obs.results.length == 1 then return none
    let results ← consumeObservation obs t
    unless targets.size == results.length do problem t s!"await needs {results.length} destinations"
    let publish := fun (targets : Array Destination) => do
      let mut slots := #[]
      for target in targets, src in results do
        let dst ← match target with
          | .temporary => pure src
          | .bind n true => nameLocal n src *> pure src
          | .bind n false => do
            let dst ← writablePlace n
            publishResult n.toSite dst src
            pure dst
          | .place dst => publishResult t.toSite dst src *> pure dst
        slots := slots.push dst
      return slots
    if yielding then
      let calls := (← get).calls
      let roles : List YieldRole ← results.mapM fun src => do
        let ty? ← placeType src
        return {loan := ty?.any calls.reborrows,ty?}
      if let some slots ← yieldRow roles publish then return some slots
    return some (← publish targets)
  let some call ← expressionCall? expr (scalarPrefix || targets.size == 1) | return none
  if scalarPrefix && call.callee.successResults.length == 1 then return none
  if yielding then
    let roles ← (operandContext (← get)).yieldRoles call.callee call.args
    if let some slots ← yieldRow roles (fun slots => evaluator.callResults call (some slots)) then
      return some slots
  some <$> evaluator.callResults call (some targets)

/-- The first borrowing yield establishes the actual owners. Other
    arms may reuse them only with the same ordered storage types. -/
def yieldOperand (dst : String) (e : Expr) (work : Compile α) : Compile α := do
  let since := (← get).mark
  let prior := (← get).choiceLenders?
  let homes? := BlockValue.lenders? (← get).blockValue? dst
  let plan? ← match homes? with
    | some homes => do Expressions.ownerPlan? e dst ((← placeType dst).getD "word") homes
    | none => pure none
  if let some p := plan? then
    modify fun s => {s with choiceLenders? := some p}
  let v ← work
  if plan?.isSome then modify fun s => {s with choiceLenders? := prior}
  let s ← get
  if homes?.isNone && s.mark > since && s.types[dst]?.any s.calls.selectsLender then
    let hints := operandHints s (bindingHint true)
    let pending ← do
      letI := operandLift (e.site.token "match")
      hints.lendingSteps lenderCall? e s.types[dst]! since s.closing
    modify fun st => {st with blockValue? := st.blockValue?.map (BlockValue.lent dst since pending st.types)}
  return v

/-- Each initializer sees the enclosing bindings. Its result slot becomes
    the new local directly, including for a borrow or an owned record. -/
def declareTuple (names : Array Token) (values : Array Expr) : Compile (Array String) := do
  let one := fun e => do
    let e ← prepareSelection e
    if let some call ← expressionCall? e then
      let #[slot] ← evaluator.callResults call none | problem call.target "expected one result in this position"
      return slot
    let slot ← freshSlot (← initialHint e)
    discard <| evaluator.value e (some slot)
    return slot
  let siblings ← evaluator.lendResults? none values.toList
  let slots ← siblings.elim (Expressions.stageOperands <| values.mapM fun e => do
    let slot ← one e
    let s ← get
    if (← placeType slot).any (s.calls.needsTupleDrop s.shapes) then closeOnExit e.site ["drop",slot] false
    return slot) pure
  for (n,slot) in names.zip slots do nameStorage n slot
  return slots

def expressionValue (e : Expr) := evaluator.word e

def expressionIndex (e : Expr) := evaluator.coordinateInput e

/-- Unprefixed procedure statements and tests supply only live inputs.
    A primitive keeps its own operand grammar. -/
def logicalCall? : Compile (Option ResolvedCall) := do
  let cursor := (← get).cursor
  unless callOpening (fun i => (cursor.tokenAt (cursor.pos+i)).text) do return none
  match valueExpression 1 cursor with
  | .error _ rest =>
    let t := rest.tokenAt
    if t.text == "?" then problem t "remove '?' because an argument already propagates refusal to the caller"
    return none
  | .ok e next =>
    let some call ← expressionCall? e | return none
    modify fun s => {s with cursor := next}
    return some call

def callStatement (call : ResolvedCall) : Compile Unit := do
  unless ← accept ";" do
    let t ← peek
    if t.text == "?" then problem t "remove '?' because an ordinary call already propagates refusal"
    problem t "use 'invoke' with an explicit call continuation"
  discard <| evaluator.callResults call none

def expressionTo (dest : String) (e : Expr) : Compile Unit :=
  discard <| evaluator.value e (some dest)

def savePlaceIndex (position : Expr) : Compile PlaceIndex := do
  if let .literal _ n := position then return .literal n
  let value ← evaluator.coordinateInput (placeCoordinate (← get).cursor position)
  return .saved (← saveIndex position.site value)

/-- Selectors and calls see the same bindings, including opened children.
    Keep only the declaration lookup, not the state or its mutable caches. -/
def State.selectedNames (s : State) :=
  s.shapes.selectionNames s.cursor.values? (operandContext s).declared

def bindPlaceNames (b : PlaceBinding) (indices : List PlaceIndex) : Compile Unit := do
  let s ← get
  if let some why := s.missingInput? b.target then
    syntaxP <| Surface.parseError b.target "S_NAME" why
  let base := s.path (selectedPath s.selectedNames b.path)
  let names ← match b.resolve s.calls s.shapes s.types s.cursor.fieldNames base indices with
    | .ok names => pure names
    | .error why => problem b.target why
  for (alias,path) in names do
    let s ← get
    let selected := if let .fields [] (some gap) := b.names then s.role? {gap with text := alias.text}
      else some alias
    let some alias := selected | continue
    s.checkLocal alias (some path)
    let key := if b.target.role matches .forwarded then b.target.toSite.token alias.text else alias
    nameProjection key path

def operand : Compile String := do evaluator.word (← syntaxP valueExpression)

end Vive.Surface.Frame
