-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.ByteTable
import Vive.Surface.Frame.PlaceBinding
import Vive.Surface.Frame.Expressions.Calls
import Vive.Surface.Frame.Expressions.Value
import Vive.Surface.Frame.Logical.Updates

/-! Entry points for lowering framed expressions and calls. -/

namespace Vive.Surface.Frame

namespace Expressions

mutual
  private partial def value (e : Expr) (dest expected : Option String) (checked : Bool) : Compile String :=
    Evaluator.lowerValue ⟨value,callResults⟩ e dest expected checked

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
def bindCall? (targets : Array Destination) (expr : Expr) (scalarPrefix := false) :
    Compile (Option (Array String)) := do
  if let .awaitTask t arg := expr then
    let obs ← observation t arg
    if scalarPrefix && obs.results.length == 1 then return none
    let results ← consumeObservation obs t
    unless targets.size == results.length do problem t s!"await needs {results.length} destinations"
    let mut slots := #[]
    for target in targets, src in results do
      let dst ← match target with
        | .temporary => pure src
        | .bind n true => nameLocal n src false *> pure src
        | .bind n false => do
          let dst ← writablePlace n
          publishResult n.toSite dst src
          pure dst
        | .place dst => publishResult t.toSite dst src *> pure dst
      slots := slots.push dst
    return some slots
  let some call ← expressionCall? expr (scalarPrefix || targets.size == 1) | return none
  if scalarPrefix && call.callee.successResults.length == 1 then return none
  some <$> evaluator.callResults call (some targets)

/-- Each initializer sees the enclosing bindings. Its result slot becomes
    the new local directly, including for a borrow or an owned record. -/
def declareTuple (names : Array Token) (values : Array Expr) : Compile (Array String) := do
  let one := fun e => do
    let e ← prepareSelection e
    if let some call ← expressionCall? e then
      let #[slot] ← evaluator.callResults call none | problem call.target "expected one result in this position"
      return slot
    let slot ← freshSlot (← bindingType e)
    discard <| evaluator.word e (some slot)
    return slot
  let siblings ← evaluator.lendResults? none values.toList
  let slots ← siblings.elim (values.mapM one) pure
  for (n,slot) in names.zip slots do nameLocal n slot false
  return slots

def expressionValue (e : Expr) := evaluator.word e

def expressionIndex (e : Expr) := evaluator.coordinateInput e

/-- Unprefixed procedure statements and tests supply only live inputs.
    A primitive keeps its own operand grammar. -/
def logicalCall? (tested := false) : Compile (Option ResolvedCall) := do
  let cursor := (← get).cursor
  unless callOpening (fun i => (cursor.tokenAt (cursor.pos+i)).text) do return none
  let .ok e next := valueExpression 1 cursor | return none
  if tested && !(e matches .call ..) then return none
  let some call ← expressionCall? e | return none
  modify fun s => {s with cursor := next}
  return some call

def callStatement (call : ResolvedCall) : Compile Unit := do
  unless ← accept ";" do
    problem (← peek) "use 'invoke' with an explicit call continuation"
  discard <| evaluator.callResults call none

def expressionTo (dest : String) (e : Expr) : Compile Unit := do
  if let .unary marker rhs := e then
    if marker.text == Logical.Updates.checkedField then
      discard <| evaluator.payload rhs dest true
      return
  discard <| evaluator.word e (some dest)

def savePlaceIndex (position : Expr) : Compile PlaceIndex := do
  if let .literal _ n := position then return .literal n
  let value ← evaluator.coordinateInput (placeCoordinate (← get).cursor position)
  if (← get).logical.readOnly.contains value then return .saved value
  let saved ← freshWord
  emit position.site ["set",saved,value]
  return .saved saved

def bindPlaceNames (b : PlaceBinding) (indices : List PlaceIndex) : Compile Unit := do
  let s ← get
  let symbols := s.shapes.withSelections s.cursor.values? s.types s.bindings s.cursor.fieldNames
  let base := s.path (selectedPath symbols b.path)
  let names ← match b.resolve s.calls s.shapes s.types s.cursor.fieldNames base indices with
    | .ok names => pure names
    | .error why => problem b.target why
  for (alias,path) in names do
    let s ← get
    let selected := if let .fields [] (some gap) := b.names then s.role? {gap with text := alias.text}
      else some alias
    let some alias := selected | continue
    s.checkLocal alias
    modify fun st => {(st.bindPlace alias.text path) with scope := st.scope.insert alias.text}

def operand : Compile String := do evaluator.word (← syntaxP valueExpression)

/-- A named descriptor is already in place. Capture a computed element
    directly into its declared carrier. -/
def byteTableRow (e : Expr) : Compile String := do
  let ty := "bytes"
  let some row := ByteTable.rowValue? e (← declaredByteType? e)
    | evaluator.word e none (some ty)
  let dst ← freshSlot ((← get).initialType ty row)
  evaluator.word row (some dst) (some ty)

def expressionInto (dest : String) : Compile Unit := do
  discard <| evaluator.word (← syntaxP valueExpression) (some dest)

end Vive.Surface.Frame
