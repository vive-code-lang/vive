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
  private partial def value (e : Expr) (dest expected : Option String)
      (checked test : Bool) : Compile String :=
    Evaluator.lowerValue ⟨value,callResults⟩ e dest expected checked test

  private partial def callResults (call : ResolvedCall) (dests : Option (Array Destination))
      (expected : Option String) (test? : Option TestedCall) : Compile (Array String) :=
    Evaluator.lowerCall ⟨value,callResults⟩ call dests expected test?
end

def evaluator : Evaluator := ⟨value,callResults⟩

end Expressions

open Expressions

def prepareSelection (e : Expr) := evaluator.prepareSelection e

def callOperands (target : Token) := evaluator.callOperands target

private def ResolvedCall.bind (call : ResolvedCall) (targets : Array Token) (declaration := false) : Compile Unit := do
  discard <| evaluator.callResults call (some (targets.map (Destination.bind · declaration)))

def bindCall? (targets : Array Token) (expr : Expr) (declaration := false) : Compile Bool := do
  if let .awaitTask t arg := expr then
    let results ← consumeObservation (← observation t arg) t
    unless targets.size == results.length do problem t s!"await needs {results.length} destinations"
    for n in targets, src in results do
      if declaration then nameLocal n src false
      else publishResult n.toSite (← writablePlace n) src
    return true
  let some call ← expressionCall? expr (targets.size == 1) | return false
  call.bind targets declaration
  return true

/-- Each initializer sees the enclosing bindings. Its result slot becomes
    the new local directly, including for a borrow or an owned record. -/
def declareTuple (names : Array Token) (values : Array Expr) : Compile Unit := do
  let slots ← values.mapM fun e => do
    let e ← prepareSelection e
    if let some call ← expressionCall? e then
      let #[slot] ← evaluator.callResults call none | problem call.target "expected one result in this position"
      return slot
    let slot ← freshSlot (← bindingType e)
    discard <| evaluator.word e (some slot)
    return slot
  for (n,slot) in names.zip slots do nameLocal n slot false

def returnCall? (destinations : List String) (expr : Expr) (scalarPrefix := false) : Compile Bool := do
  if let .awaitTask t arg := expr then
    let obs ← observation t arg
    if scalarPrefix && obs.results.length == 1 then return false
    let results ← consumeObservation obs t
    unless destinations.length == results.length do problem t "task result and return arity differ"
    for dst in destinations, src in results do publishResult t.toSite dst src
    return true
  let some call ← expressionCall? expr (scalarPrefix || destinations.length == 1) | return false
  if scalarPrefix && call.callee.successResults.length == 1 then return false
  discard <| evaluator.callResults call (some (destinations.toArray.map Destination.place))
  return true

def expressionValue (e : Expr) := evaluator.word e

def expressionIndex (e : Expr) := evaluator.coordinateInput e

def invokeExpression (e : Expr) : Compile Unit := do
  if forwardsTuple e then
    if let some call ← expressionCall? e then
      if let some names := call.callee.tupleNames? then
        let slots := names.toArray.map fun n => Destination.forwarded (call.target.toSite.token n)
        return ← discard <| evaluator.callResults call (some slots)
  discard <| expressionValue e

def expressionTo (dest : String) (e : Expr) : Compile Unit := do
  if let .unary marker rhs := e then
    if marker.text == Logical.Updates.checkedField then
      discard <| evaluator.payload rhs dest true
      return
  discard <| evaluator.word e (some dest)

def savePlaceIndex (position : Expr) : Compile PlaceIndex := do
  if let .literal _ n := position then return .literal n
  let value ← evaluator.coordinateInput (placeCoordinate (← get).cursor position)
  if (← get).logical.any (·.readOnly.contains value) then return .saved value
  let saved ← freshWord
  emit position.site ["set",saved,value]
  return .saved saved

def bindPlaceNames (b : PlaceBinding) (indices : List PlaceIndex) (cells : Option Core.PackedFormat := none) : Compile Unit := do
  let s ← get
  let symbols := s.shapes.withSelections s.calls s.cursor.values? s.types s.bindings s.cursor.fieldNames s.cursor.procedureNames
  let base := s.path (selectedPath symbols b.path)
  let names ← match b.resolve s.calls s.shapes s.types s.cursor.fieldNames base indices cells with
    | .ok names => pure names
    | .error why => problem b.target why
  for (alias,path) in names do
    if (← get).scope.contains alias.text then problem alias s!"duplicate local '{alias.text}'"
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
