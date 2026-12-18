-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Expressions.Place
import Vive.Surface.Frame.Expressions.Constructor
import Vive.Surface.Frame.Host
import Vive.Surface.Bounds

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
  let st ← get
  let calls := st.calls
  if let some method := t.indexedMethod? then
    let some place := args[0]? | return none
    let receiver := storedReceiver place
    let ty? ← if let some path ← indexedPath? receiver then pure (some path.ty) else fieldType? receiver
    let some ty := ty? | return none
    let target ← liftM <| calls.requireMethod (← get).cursor.path t.toSite ty method
    let token := targetToken t target
    return (← lookupCall token).map fun c =>
      let mode := calls.receiverMode c ty
      let arg := if mode.isEmpty then place else Expr.unary (place.site.token mode) place
      ⟨token,args.set! 0 arg,c⟩
  let indexedType := fun place => do return (← indexedPath? place).map (·.ty)
  let some (receiver,target) ← calls.receiverTarget? st.shapes t st.cursor nameType indexedType | return none
  let token := targetToken t target
  return (← lookupCall token).map fun c =>
    let (recv,mode) := calls.receiverInput c receiver
    let arg := if mode.isEmpty then recv else Expr.unary (t.toSite.token mode) recv
    ⟨token, #[arg] ++ args, c⟩

def resolveCall? (t : Token) (args : Array Expr) (expression := true)
    (target : Option String := none) : Compile (Option ResolvedCall) := do
  if t.isIntrinsic || t.isConstructor || contextualConstructor t.text then return none
  if t.isReceiver || t.indexedMethod?.isSome then return ← receiverCall? t args
  let token := targetToken t (← target.elim (callAt t) pure)
  if t.text.contains '.' && !(← hasCall (Source.Targets.name token.text)) then
    if let some c ← receiverCall? t args then return some c
  return (← lookupCall token expression).map fun c => ⟨token, args, c⟩

def expressionCall? (expr : Expr) (scalar := true) : Compile (Option ResolvedCall) :=
  match expr with
  | .call t args => resolveCall? t args scalar
  | _ => pure none

def ResolvedCall.operands (call : ResolvedCall) : Compile (Array Expr) := do
  let ⟨t,args,callee⟩ := call
  let inputs := callee.inputs
  let form := argumentForm args id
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

def producerInputs? : Callables.Producer Compile := fun t args => do
  let some call ← resolveCall? t args | return none
  return some (call.target.text,(← call.operands).toList)

def initialType (ty : String) (e : Expr) : Compile String := do
  let st ← get
  st.calls.initialType st.signature st.path (st.types[·]?) ty e
    (LocalCall.lender? st.localCalls) producerInputs?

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

private def numberHint (hint : Compile String) : Compile String := do
  let ty ← hint
  let s ← get
  return s.shapes.numberType s.calls.storageType? ty

def floatInputType (hint : Expr → Compile String) (args : Array Expr) : Compile String := do
  (operandHints (← get) hint).floatInputType args.toList

def numericConstructor? (t : Token) : Compile (Option String) := do
  let s ← get
  if t.isReceiver then return none
  let bound := if t.isConstructor then fun _ => pure false else hasCall
  s.shapes.numericConstructor? s.calls.nominals bound t.text

def encodingType? (field : Token) (ty : String) : Compile (Option Core.Ty) := do
  let s ← get
  let scalar := s.shapes.scalarOperand? s.calls.storageType? ty
  if scalar matches some .boolean then problem field booleanEncodingError
  return scalar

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
  unless (← encodingType? field (← typeOf value)).isSome do return none
  let count ← match bitCount count with
    | .ok width => pure width
    | .error message => problem field message
  let start := if first matches .literal _ 0 then none else some first
  return some (field.toSite,.field value field,start,count)

def childEditHint (descriptor := false) : String :=
  "A mutslice window lends a shared slice. " ++ if descriptor then
    "Bind the slice to a local before passing it with 'edit'."
  else "Pass 'edit child[lo..hi]' to a mutslice parameter, or use 'split.call' for two children."

def invalidWindow (site : Site) (parent : String) : Compile α := do
  let ty := (← get).calls.storageType? parent
  problem (site.token "[") <| if (ty.bind Core.ExclusiveSlices.element?).isSome then childEditHint
    else "expected a contiguous sequence and compatible window access"

def residentSource (read : ResidentRead) (t : Token) (args : Array Expr) : Compile (String × String) := do
  let indexed := read matches .indexed
  unless args.size == (if indexed then 2 else 1) do
    problem t (if indexed then "use slots.take(store, index)" else s!"use {t.text}(store)")
  let some root := storagePlace? args[0]! | problem t "name the storage to read from"
  let handle ← resolveOperand root
  let some item := (← get).calls.itemType? read (← placeType handle)
    | problem root (if read matches .loan then "expected a compaction cursor" else "expected editable storage")
  return (handle,item)

partial def bindingHint (projecting : Bool) (e : Expr) : Compile String := do
  if booleanSyntax e then return "bool"
  if arithmeticInput e then
    if let some ty ← (operandHints (← get) (bindingHint true)).toOperandContext.contextualScalar? e then return ty
  let projecting := projecting || (producer? e).isSome
  let bindingType := bindingHint projecting
  match e with
  | .field base field =>
    if let some (_,role) ← (← get).calls.byteField? declaredByteType? base field then
      return role.spelling
  | .unary .. =>
    if let some (_,ty) ← byteProjection? e then return ty.spelling
  | .index .. | .window .. =>
    if (← bitField? bindingType e).isSome then return "word"
  | _ => pure ()
  if e matches .field .. | .index .. then
    if let some path ← hostPath? e then
      return (← get).calls.hostStorage path.type
  match e with
  | .awaitTask op arg => return (← placeType (← awaitResult op arg).2).get!
  | .window parent site .. | .unary { text := "edit", .. } (.window parent site ..) =>
    if let some w ← arrayWindow? e then
      return (← get).calls.spelling (.view (e matches .unary ..) w.elem)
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
      if let some ty := (← get).calls.byteFieldType? owner field then return ty
      if (EncodingPart.ofName? field.text).isSome then
        if (← encodingType? field owner).isSome then return "word"
      if let .ok ty := (← get).shapes.project owner [field.text] then return ty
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
    let operand := bindingHint (projecting || arithmeticOperator op.text)
    return ← Expr.foldInfix arithmeticOperator op x y (fun arg _ => operand arg) fun op x y first second => do
      let left ← numberHint (pure first)
      if (IntegerOp.shift? op.text).isSome then return arithmeticType left
      let right ← numberHint second
      (operandHints (← get) (bindingHint true)).toOperandContext.binaryType op.text x y left right
  | .call t args =>
    if projecting then
      if let some ty := (producerType? (← get) t args).bind (·.known.spelling?) then return ty
    let save (ty : String) (fields : Option (List (Expr × String))) : Compile String := do
      if projecting then modify fun s : State =>
        {s with producers := s.producers.insert (t.line,t.column,.ordinary) ⟨t,args,⟨some ty,.typed⟩,fields,none⟩}
      return ty
    if t.text == "if word" then
      let #[_,a,b] := args | problem t "expected two conditional values"
      let h : OperandContext Compile := {operandContext (← get) with valueType? := some (bindingHint true)}
      let ty ←
        letI := operandLift t
        h.choiceType a b (bindingHint true a) (bindingHint true b) (← heldDescriptor? e)
      if (h.calls.storageType? ty).any (fun u => u.referent matches .named .. | .array ..) then
        if (← h.sharedChoice? e).isNone then
          syntaxP <| parseError t "S_TYPE" mixedAggregateChoice
      return ← save ty none
    if t.intrinsic "static" then return "f64"
    let target ← callAt t
    let resolved := {t with text := target}
    if t.floatIntrinsic?.isSome then return ← floatInputType (bindingHint true) args
    if t.intrinsic "nameof" then return "bytes"
    if t.isIntrinsic then
      if let some read := ResidentRead.ofName? target then return (← residentSource read resolved args).2
      return (allocationType? target).getD "word"
    if let .fromBits ty := t.role then return ty
    if let some ty ← numericConstructor? resolved then return ty
    if projecting then
      if let some call ← resolveCall? t args true (some target) then
        let s ← get
        let hints := operandHints s bindingType
        let captured? := LocalCall.lender? s.localCalls call.target.text
        let result ←
          letI := operandLift t
          hints.producedType? s.path captured? call.callee (Array.toList <$> call.operands)
        if let some ty := result then
          unless ty.isEmpty do
            if call.callee.typeParams.isEmpty then return ty
            return ← save ty none
        if call.callee.successResults.any (·.type == some "") then
          syntaxP <| Surface.parseError t "S_INFERENCE" s!"declare the result type of '{t.text}' to resolve this call"
    let calls := (← get).calls
    if let .ok (some call) := if t.isConstructor || t.isReceiver then .ok none else calls.lookup target then
      if let [out] := call.successResults then
        if let some ty := out.type then
          if ty == "f32" || ty == "f64" then return ty
    if t.text == "[]" then return ← save (← arrayType (bindingHint true) t args) none
    if let some (ty,.named record) := constructorType? (← get).shapes (← get).calls t none then
      if record.tag.isSome then
        if (← resolveCall? t args true (some target)).isSome then return "word"
      if record.needsInference then
        let (name,fields) ← recordItems (bindingHint true) t args ty record
        return ← save name (some fields)
      return ty
  | .unary op arg =>
    if op.text == "&" then
      if projecting && (producer? arg).isSome then
        return "ref<" ++ unanchored (← bindingType arg) ++ ">"
      if let some path ← borrowedPath? op arg then return "ref<" ++ path.ty ++ ">"
      return ← (← resolvePlace op arg).borrowType op
    if negativeAtom e then return "i64"
    if op.text == "move" then return (← transfer op arg).2.2
    if op.text == "~" then return ← numberHint (bindingHint true arg)
    if op.text == "-" then return arithmeticType (← numberHint (bindingHint true arg))
    if projecting && op.text == "edit" then return ← bindingType arg
  | _ => pure ()
  return "word"

def numberType (e : Expr) : Compile String := do
  if let some ty := integerDefault? e then return ty
  numberHint (bindingHint true e)

end Expressions

def bindingType := bindingHint false

def initialHint (e : Expr) (projecting := false) : Compile String := do
  if (← (Expressions.operandContext (← get)).unresolved? [e]).isSome then
    problem (e.site.token ".") ".(...) needs an expected type. Name the type of this value"
  Expressions.bindingHint projecting e

end Vive.Surface.Frame
