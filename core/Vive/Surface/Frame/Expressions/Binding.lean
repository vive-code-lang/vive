-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Expressions.Place
import Vive.Surface.Frame.Expressions.Constructor
import Vive.Surface.Frame.Host
import Vive.Surface.Bounds
import Vive.Source.Float

/-! Infer expression types and resolve calls without evaluating their operands. -/

namespace Vive.Surface.Frame

open Expressions

structure ResolvedCall where
  target : Token
  args : Array Expr
  callee : Callable

/-- Method syntax supplies the receiver as the first argument to an ordinary
    procedure. Resolve it before choosing a result context. -/
def receiverCall? (t : Token) (args : Array Expr) : Compile (Option ResolvedCall) := do
  let calls := (← get).calls
  if let some method := t.indexedMethod? then
    let some place := args[0]? | return none
    let some path ← indexedPath? place | return none
    let target ← liftM <| calls.requireMethod (← get).cursor.path t.toSite path.ty method
    let token := targetToken t target
    return (← lookupCall token).map fun c =>
      let mode := calls.receiverMode c path.ty
      let arg := if mode.isEmpty then place else Expr.unary (place.site.token mode) place
      ⟨token,args.set! 0 arg,c⟩
  let indexedType := fun place => do return (← indexedPath? place).map (·.ty)
  let some (receiver,target) ← calls.receiverTarget? t (← get).cursor nameType indexedType | return none
  let token := targetToken t target
  return (← lookupCall token).map fun c =>
    let (recv,mode) := calls.receiverInput c receiver
    let arg := if mode.isEmpty then recv else Expr.unary (t.toSite.token mode) recv
    ⟨token, #[arg] ++ args, c⟩

def resolveCall? (t : Token) (args : Array Expr) (expression := true) : Compile (Option ResolvedCall) := do
  if t.isIntrinsic || t.isConstructor || contextualConstructor t.text then return none
  if t.isReceiver || t.indexedMethod?.isSome then return ← receiverCall? t args
  let token := targetToken t (← callAt t)
  if t.text.contains '.' && !(← hasCall (Source.Targets.name token.text)) then
    if let some c ← receiverCall? t args then return some c
  return (← lookupCall token expression).map fun c => ⟨token, args, c⟩

def expressionCall? (expr : Expr) (scalar := true) : Compile (Option ResolvedCall) :=
  match expr with
  | .propagate _ e => expressionCall? e scalar
  | .call t args => resolveCall? t args scalar
  | _ => pure none

def ResolvedCall.operands (call : ResolvedCall) : Compile (Array Expr) := do
  let ⟨t,args,callee⟩ := call
  let inputs := callee.inputs
  let form := argumentForm args id
  if !(form matches .positional) && !callee.logical then
    problem t "named or forwarded expression inputs require a logical signature"
  let args ← if form matches .forwarded then do
    let mode := (← get).inputViews.forwardedMode callee
    let expanded ← expandArguments t args.toList inputs (·.name) mode (·.byValue) callee.frame.logical
    pure expanded.toArray
  else pure args
  if (form matches .named) || (args.size < inputs.length && callee.frame.logical.any (·.defaults?.isSome)) then
    match callee.namedInputs t.toSite inputs args.toList id (fun _ e => e) id with
    | .ok xs => return xs.toArray
    | .error why => problem t why
  unless inputs.length == args.size do problem t s!"{t.tagName} expects {inputs.length} inputs"
  return args

namespace Expressions

def observation (op : Token) (arg : Expr) : Compile Observation := do
  let .name name := arg | problem op "await requires a scoped task name"
  let st ← get
  let some obs := st.observations[st.path name.text]?
    | problem name s!"'{name.text}' is not a task observation in this scope"
  return obs

def consumeObservation (obs : Observation) (op : Token) : Compile (List String) := do
  emit op.toSite ["unpack",obs.ticket]
  return obs.results

def awaitResult (op : Token) (arg : Expr) : Compile (String × String) := do
  let obs ← observation op arg
  let [result] := obs.results | problem op "bind all task results together"
  return (obs.ticket, result)

def intrinsicAvailable (t : Token) : Compile Bool := do
  if t.isIntrinsic then return true
  let s ← get
  return !(← hasCall t.text) && (s.shapes.lookup? (s.calls.nominals.resolve t.text)).isNone

def intrinsicReflection (t : Token) : Compile Bool :=
  if Callables.reflectionBuiltin t.text then intrinsicAvailable t else pure false

def staticFloat (t : Token) : Compile Bool := do
  unless t.text == "static" do return false
  unless (← callAt t) == "static" do return false
  intrinsicAvailable t

def floatIntrinsic? (t : Token) : Compile (Option Source.FloatIntrinsic) := do
  let some op := Source.FloatIntrinsic.ofName? t.text | return none
  return if ← intrinsicAvailable t then some op else none

/-- A floating expression with no typed operand can use a peer's precision. -/
def contextualFloat : Expr → Compile Bool
  | .name t => pure t.isDecimal
  | .call t ⟨args⟩ => do
    if ← staticFloat t then return true
    unless (Source.FloatIntrinsic.ofName? t.text).isSome do return false
    unless (← floatIntrinsic? {t with text := ← callAt t}).isSome do return false
    for arg in args do
      unless (decimalAtom? arg).isSome || (← contextualFloat arg) do return false
    return true
  | .unary _ e => contextualFloat e
  | .binary op a b => do
    if (extremum op.text && (decimalAtom? a).isSome) || (← contextualFloat a) then
      return (decimalAtom? b).isSome || (← contextualFloat b)
    return (decimalAtom? a).isSome && (← contextualFloat b)
  | _ => pure false

private def numberHint (hint : Compile String) : Compile String := do
  let ty ← hint
  let s ← get
  return s.shapes.numberType s.calls.storageType? ty

def floatInputType (hint : Expr → Compile String) (args : Array Expr) : Compile String := do
  for arg in args do
    unless ← contextualFloat arg do
      if let some ty ← floatName? (← numberHint (hint arg)) then return ty
  return "f64"

def numericConstructor? (t : Token) : Compile (Option String) := do
  let s ← get
  if t.isReceiver then return none
  let bound := if t.isConstructor then fun _ => pure false else hasCall
  s.shapes.numericConstructor? s.calls.nominals bound t.text

def bitsConstructor? (target : Token) : Compile (Option (String × Core.Ty)) := do
  let s ← get
  let some (spelling,name,ty) := s.shapes.bitTarget? target (s.calls.appliedAt? target) | return none
  if (← nameType spelling).isSome || (← hasCall (← callAt target)) then return none
  return some (name,ty)

def encodingType? (ty : String) : Compile (Option Core.Ty) := do
  return (← get).shapes.bitType? ty

private def encodedWindow? : Expr → Option (Expr × Token × Expr × Expr)
  | .index (.field value field) site first =>
    if field.text == "bits" then some (value,field,first,.literalAt site 1) else none
  | .window (.field value field) _ first count =>
    if field.text == "bits" then some (value,field,first,count) else none
  | _ => none

/-- Distinguish scalar selectors from columns and sequence fields without evaluating
    the receiver or start. An omitted start needs no shift. -/
def bitField? (typeOf : Expr → Compile String) (e : Expr) : Compile (Option (Site × Expr × Option Expr × Expr)) := do
  let some (value,field,first,count) := encodedWindow? e | return none
  if (← indexedTable? (.field value field)).isSome then return none
  unless (← encodingType? (← typeOf value)).isSome do return none
  if let .error message := checkBitCount count then problem field message
  let start := if first matches .literal _ 0 then none else some first
  return some (field.toSite,.field value field,start,count)

private def isProducer : Expr → Bool
  | .awaitTask .. | .call .. => true
  | .propagate _ arg => isProducer arg
  | _ => false

/-- Select a field or index from a computed window or a producer's result. -/
def producer? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .unary {text := "&", ..} arg => producer? arg
  | .unary {text := "edit", ..} arg => if clipped arg then producer? arg else none
  | .field base _ | .index base .. | .window base .. =>
    if isProducer base || Callables.projectsWindow e then some (base,e) else producer? base
  | _ => none

def childEditHint (descriptor := false) : String :=
  "A mutslice window lends a shared slice. " ++ if descriptor then
    "Bind the slice to a local before passing it with 'edit'."
  else "To edit a range, split the child again with 'split.call'."

def invalidWindow (site : Site) (parent : String) : Compile α := do
  let ty := (← get).calls.storageType? parent
  problem (site.token "[") <| if (ty.bind Core.ExclusiveSlices.element?).isSome then childEditHint
    else "expected a contiguous sequence and compatible window access"

partial def bindingHint (projecting : Bool) (e : Expr) : Compile String := do
  if booleanSyntax e then return "bool"
  let projecting := projecting || (producer? e).isSome
  let bindingType := bindingHint projecting
  if let some selected ← fixedPacket? e then return ← bindingType selected
  if let some (_,ty) ← byteProjection? e then return ty.spelling
  if (← bitField? bindingType e).isSome then return "word"
  if let some ty ← hostType? e then return ty
  match e with
  | .awaitTask op arg => return (← placeType (← awaitResult op arg).2).get!
  | .propagate _ v => return ← bindingType v
  | .window parent site .. | .unary { text := "edit", .. } (.window parent site ..) =>
    if let some w ← arrayWindow? e then
      return (Core.Ty.view (e matches .unary ..) w.elem).spelling
    let src ← bindingType parent
    let some (_,ty) := (← get).calls.window? src (e matches .unary ..) | invalidWindow site src
    return ty
  | .name n =>
    if n.isDecimal then return "f64"
    return (← operandType n).getD "word"
  | .field base field =>
    if let .endpoint ty := field.role then return ty
    if field.role matches .typeQuery _ then return "word"
    if let some path ← indexedPath? e then return path.ty
    if let some ty ← fieldType? e then return ty
    if projecting then
      let owner ← bindingType base
      if let some (_,f) ← packedMember? base field (some owner) then
        if f.offset.isSome then return (PackedLayout.ofFormat f.format).valueType
      if (EncodingPart.ofName? field.text).isSome && (← encodingType? owner).isSome then return "word"
      if let .ok ty := (← get).shapes.project owner [field.text] then return ty
      if let some (_,ty) ← byteProjection? e (some owner) then return ty.spelling
  | .index base .. =>
    if let some (_,ty) ← indexedBytes? base then
      -- Indexed byte storage is a byte descriptor or a typed octet sequence.
      return (Callables.byteElement? ty).getD "u8"
    if let some item ← indexedTable? base then return item.valueType
    if let some ty ← fieldType? base then
      if let some (_,elem) := (← get).shapes.indexed? ty then return elem
    if let some path ← indexedPath? e then return path.ty
    if let some fmt ← (← get).calls.orderedLayout? declaredByteType? base then return fmt.valueType
    if let .field _ tag := base then
      if let some fmt := PackedLayout.parse? tag.text then return fmt.valueType
    if projecting then
      let ty ← bindingType base
      if let some fmt ← cellFormat? (some ty) then return (PackedLayout.ofFormat fmt).valueType
      if let some (_,elem) := (← get).shapes.indexed? ty then return elem
  | .binary op x y =>
    if (IntegerOp.shift? op.text).isSome then return ← numberHint (bindingHint true x)
    let operand := bindingHint (projecting || commonArithmetic op.text || op.text == "^")
    let left ← numberHint (operand x)
    let right ← numberHint (operand y)
    let shapes := (← get).shapes
    if extremum op.text then return (shapes.selectionType? x y left right).getD "word"
    if op.text == "^" && shapes.boolean left && shapes.boolean right then return "bool"
    return shapes.operandType x y left right (commonArithmetic op.text)
  | .call t args =>
    if let some ty ← heldDescriptor? e then return ty.spelling
    if t.text == "if word" then
      let #[_,a,b] := args | problem t "expected two conditional values"
      let s ← get
      return s.shapes.choiceType s.calls.storageType? a b (← bindingHint true a) (← bindingHint true b)
    if ← staticFloat t then return "f64"
    let target ← callAt t
    let resolved := {t with text := target}
    if (← floatIntrinsic? resolved).isSome then return ← floatInputType (bindingHint true) args
    if ← intrinsicReflection resolved then return if target == "nameof" then "bytes" else "word"
    if t.isIntrinsic then return "word"
    if let some (ty,_) ← bitsConstructor? t then return ty
    if let some ty ← numericConstructor? resolved then return ty
    if projecting then
      if let some call ← resolveCall? t args then
        let hints := operandHints (← get) bindingType
        if let some ty ← hints.producedType? call.callee (Array.toList <$> call.operands) then
          unless ty.isEmpty do return ty
        if call.callee.successResults.any (·.type == some "") then
          syntaxP <| Surface.parseError t "S_INFERENCE" s!"declare the result type of '{t.text}' to resolve this call"
    let calls := (← get).calls
    if let .ok (some call) := if t.isReceiver then .ok none else calls.lookup target then
      if let [out] := call.successResults then
        if let some ty := out.type then
          if ty == "f32" || ty == "f64" then return ty
    if t.text == "[]" then return ← arrayType (bindingHint true) t args
    if let some (ty,.named record) := constructorType? (← get).shapes (← get).calls t none then
      if record.tag.isSome then
        if (← resolveCall? t args).isSome then return "word"
      if record.needsInference then return (← recordItems (bindingHint true) t args ty record).1
      return ty
  | .unary op arg =>
    if op.text == "&" then
      if projecting && (producer? arg).isSome then
        return "ref<" ++ unanchored (← bindingType arg) ++ ">"
      if let some path ← borrowedPath? op arg then return "ref<" ++ path.ty ++ ">"
      return ← (← resolvePlace op arg).borrowType op
    if negativeAtom e then return "i64"
    if op.text == "move" then return (← transfer op arg).2.2
    if op.text == "~" || op.text == "-" then return ← numberHint (bindingHint true arg)
    if projecting && op.text == "edit" then return ← bindingType arg
  | _ => pure ()
  return "word"

def numberType (e : Expr) : Compile String :=
  numberHint (bindingHint true e)

def canBeNegative (e : Expr) : Compile Bool :=
  return (← get).shapes.canBeNegative (← numberType e)

end Expressions

def bindingType := bindingHint false

end Vive.Surface.Frame
