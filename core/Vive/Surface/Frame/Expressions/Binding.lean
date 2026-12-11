-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.Expressions.Place
import Vive.Surface.Frame.Expressions.Constructor
import Vive.Surface.Frame.CodeNames.Data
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
  unless (← get).logical.isSome do return none
  let calls := (← get).calls
  let observe (receiver : Core.Ty) (method : String) : Compile Unit :=
    modify fun s => {s with memberLookups := s.memberLookups.insert (receiver,method)}
  let findCall (name : String) : Compile (Option String) := do
    let target ← callTarget name
    return if ← hasCall (Source.Targets.name target) then some target else none
  if let some method := t.indexedMethod? then
    let some place := args[0]? | return none
    let some path ← indexedPath? place | return none
    let some target ← calls.methodTarget? path.ty method true findCall observe | return none
    let token := {t with text := target}
    return (← lookupCall token).map fun c =>
      let mode := calls.receiverMode c path.ty
      let arg := if mode.isEmpty then place else Expr.unary (place.site.token mode) place
      ⟨token,args.set! 0 arg,c⟩
  let indexedType := fun place => do return (← indexedPath? place).map (·.ty)
  let some (receiver,target) ← calls.receiverTarget? t (← get).cursor nameType indexedType findCall observe | return none
  let token := {t with text := target}
  return (← lookupCall token).map fun c =>
    let (recv,mode) := calls.receiverInput c receiver
    let arg := if mode.isEmpty then recv else Expr.unary (t.toSite.token mode) recv
    ⟨token, #[arg] ++ args, c⟩

def resolveCall? (t : Token) (args : Array Expr) (expression := true) : Compile (Option ResolvedCall) := do
  if contextualConstructor t.text then return none
  if t.indexedMethod?.isSome then return ← receiverCall? t args
  let token := {t with text := ← callTarget t.text}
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
  let args ← match form with
    | .positional =>
      if args.size < inputs.length then pure (args ++ (callee.defaultInputs t.toSite args.size).toArray)
      else pure args
    | .named =>
      match callee.namedInputs t.toSite inputs args.toList id (fun _ e => e) id with
      | .ok xs => pure xs.toArray
      | .error why => problem t why
    | .forwarded => do
      let s ← get
      let mode := s.calls.forwardedMode callee (fun n => s.types[s.path n]?)
      let expanded ← expandArguments t args.toList inputs (·.name) mode (·.byValue) callee.frame.logical
      pure expanded.toArray
  unless inputs.length == args.size do
    if let some values := callee.frame.logical.bind (·.defaults?) then
      problem t s!"{t.text} expects {inputs.length - values.length} to {inputs.length} inputs"
    problem t s!"{t.text} expects {inputs.length} inputs"
  return args

/-- Resolve a producer's scalar context before evaluating its inputs.
    Final admission uses the actual places at the call's operand position. -/
private def ResolvedCall.resultHint? (call : ResolvedCall) (typeOf : Expr → Compile String) : Compile (Option String) := do
  let mut c := call.callee
  unless c.typeParams.isEmpty do
    let args ← call.operands
    let mut evidence := #[]
    for (f,e) in c.inputs.zip args.toList do
      let ty ← typeOf e
      evidence := evidence.push (f,ty)
    let .ok resolved := (← get).calls.inferExpression c evidence none | return none
    c := resolved
  let [out] := c.successResults | return none
  return out.type <|> c.frame.resultType out.name

namespace Expressions

def intrinsicAvailable (name : String) : Compile Bool := do
  let s ← get
  return s.logical.isSome && !(← hasCall name) &&
    (s.shapes.lookup? (s.calls.nominals.resolve name)).isNone

def intrinsicReflection (t : Token) : Compile Bool :=
  if t.text == "nameof" || t.text == "maskof" then intrinsicAvailable t.text else pure false

def staticFloat (t : Token) : Compile Bool := do
  unless t.text == "static" do return false
  unless (← callTarget t.text) == "static" do return false
  intrinsicAvailable "static"

def floatIntrinsic? (name : String) : Compile (Option Source.FloatIntrinsic) := do
  let some op := Source.FloatIntrinsic.ofName? name | return none
  return if ← intrinsicAvailable name then some op else none

/-- A floating expression with no typed operand can use a peer's precision. -/
def contextualFloat : Expr → Compile Bool
  | .name t => pure t.isDecimal
  | .call t ⟨args⟩ => do
    if ← staticFloat t then return true
    if (Source.FloatIntrinsic.ofName? t.text).isNone then return false
    unless (← floatIntrinsic? (← callTarget t.text)).isSome do return false
    for arg in args do
      unless (decimalAtom? arg).isSome || (← contextualFloat arg) do return false
    return true
  | .unary _ e => contextualFloat e
  | .binary _ a b => do
    if ← contextualFloat a then return (decimalAtom? b).isSome || (← contextualFloat b)
    return (decimalAtom? a).isSome && (← contextualFloat b)
  | _ => pure false

def floatInputType (hint : Expr → Compile String) (args : Array Expr) : Compile String := do
  for arg in args do
    unless ← contextualFloat arg do
      if let some ty ← floatName? (← hint arg) then return ty
  return "f64"

def numericConstructor? (name : String) : Compile (Option String) := do
  (← get).shapes.numericConstructor? hasCall name

def bitsConstructor? (target : String) : Compile (Option (String × Core.Ty)) := do
  let s ← get
  let some (spelling,name,ty) := s.shapes.bitConstructor? s.calls target | return none
  if (← nameType spelling).isSome || (← hasCall (← callTarget target)) then return none
  return some (name,ty)

def encodingType? (ty : String) : Compile (Option Core.Ty) := do
  let s ← get
  return s.shapes.bitType? ty (s.logical.bind (·.floatParam))

private def encodedWindow? : Expr → Option (Expr × Token × Expr × Expr)
  | .index (.field value field) site first =>
    if field.text == "bits" then some (value,field,first,.literalAt site 1) else none
  | .window (.field value field) _ first count =>
    if field.text == "bits" then some (value,field,first,count) else none
  | _ => none

/-- Distinguish scalar selectors from sequence fields without evaluating
    the receiver or start. An omitted start needs no shift. -/
def bitField? (typeOf : Expr → Compile String) (e : Expr) : Compile (Option (Site × Expr × Option Expr × Nat)) := do
  let some (value,field,first,count) := encodedWindow? e | return none
  unless (← encodingType? (← typeOf value)).isSome do return none
  let .literal _ width := count | problem field "expected a constant bit count"
  if width > 64 then problem field "bit count exceeds word width"
  let start := if first matches .literal {text := "..", ..} 0 then none else some first
  return some (field.toSite,.field value field,start,width)

def indexedTable? (base : Expr) : Compile (Option TableRead) := do
  let some (root,field) := tableBase? base | return none
  if !root.isColumn && (← nameType root.text).isSome then return none
  let st ← get
  match st.codes.indexedTable? (fun k => st.tables[k]?) root field with
  | .error msg => problem root msg
  | .ok none => return none
  | .ok (some item) =>
    if let some key := item.cache? then
      modify fun s => {s with tables := s.tables.insert key item.kind}
    return some item

private def isProducer : Expr → Bool
  | .propagate _ (.call ..) => true
  | .propagate _ arg => isProducer arg
  | e@(.call ..) => (PackedLayout.access? e).isNone
  | _ => false

/-- The input of a field, index or window may come from a producer call. -/
def producer? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .unary {text := "&", ..} arg => producer? arg
  | .unary {text := "edit", ..} arg => if clipped arg then producer? arg else none
  | .field base _ | .index base .. | .window base .. =>
    if isProducer base then some (base,e) else producer? base
  | _ => none

/-- Preserve binary promotion, ordering and effects at each step of a longer extremum. -/
def extremumOperands (t : Token) (args : Array Expr) : Array Expr :=
  if args.size <= 2 then args else
    let left := args.foldl (fun x y => .call t #[x,y]) args[0]! 1 (args.size - 1)
    #[left,args.back!]

partial def bindingHint (projecting : Bool) (e : Expr) : Compile String := do
  let projecting := projecting || (producer? e).isSome
  let bindingType := bindingHint projecting
  if let some selected ← fixedPacket? e then return ← bindingType selected
  if let some (_,ty) ← byteProjection? e then return ty.spelling
  if (← bitField? bindingType e).isSome then return "word"
  if let some ty ← hostType? e then return ty
  match e with
  | .propagate _ v => return ← bindingType v
  | .window parent site .. | .unary { text := "edit", .. } (.window parent site ..) =>
    if let some w ← arrayWindow? e then
      return (Core.Ty.view (e matches .unary ..) w.elem).spelling
    let some (_,ty) := (← get).calls.window? (← bindingType parent) (e matches .unary ..)
      | problem (site.token "[") "expected a contiguous sequence"
    return ty
  | .name n =>
    if n.isDecimal then return "f64"
    return (← nameType n.text).getD "word"
  | .field base field =>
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
    if let some (_,fmt) ← cellLayout? base then return fmt.valueType
    if let some item ← indexedTable? base then return item.valueType
    if let some ty ← fieldType? base then
      if let some (_,elem) := (← get).shapes.indexed? ty then return elem
    if let some path ← indexedPath? e then return path.ty
    if let some fmt := PackedLayout.access? base then return fmt.valueType
    if projecting then
      let ty ← bindingType base
      if let some fmt ← cellFormat? (some ty) then return (PackedLayout.ofFormat fmt).valueType
      if let some (_,elem) := (← get).shapes.indexed? ty then return elem
  | .binary op x y =>
    if (comparison? op.text).isNone then
      let operand := bindingHint (projecting || commonArithmetic op.text)
      return (← get).shapes.operandType x y (← operand x) (← operand y) (commonArithmetic op.text)
  | .call t args =>
    if let some ty ← heldDescriptor? e then return ty.spelling
    if t.text == "if word" then
      let #[_,a,b] := args | problem t "expected two conditional values"
      return ((← get).shapes.selectionType? true a b (← bindingHint true a) (← bindingHint true b)).getD "word"
    if ← staticFloat t then return "f64"
    let target ← callTarget t.text
    if (← floatIntrinsic? target).isSome then return ← floatInputType (bindingHint true) args
    if ← intrinsicReflection {t with text := target} then return if target == "nameof" then "bytes" else "word"
    if let some (ty,_) ← bitsConstructor? t.text then return ty
    if extremum target && !(← hasCall target) then
      if let #[a,b] := extremumOperands t args then
        let s ← get
        if let some ty := s.shapes.selectionType? s.ambientArithmetic a b (← bindingHint true a) (← bindingHint true b) then return ty
    if let some ty ← numericConstructor? target then return ty
    if projecting then
      if let some call ← resolveCall? t args then
        if let some ty ← call.resultHint? bindingType then return ty
    if let .ok (some call) := (← get).calls.lookup target then
      if let [out] := call.successResults then
        if let some ty := out.type then
          if ty == "f32" || ty == "f64" then return ty
    if t.text == "[]" then return ← arrayType (bindingHint true) t args
    if let some (ty,.named record) := constructorType? (← get).shapes (← get).calls t.text none then
      if record.needsInference then return (← recordItems (bindingHint true) t args ty record).1
      return ty
  | .unary op arg =>
    if op.text == "&" then
      if projecting && (producer? arg).isSome then
        return "ref<" ++ unanchored (← bindingType arg) ++ ">"
      if let some path ← borrowedPath? op arg then return "ref<" ++ path.ty ++ ">"
      return ← (← resolvePlace op arg).borrowType op
    if negativeAtom e && (← get).logical.isSome then return "i64"
    if op.text == "move" then return (← transfer op arg).2.2
    if op.text == "~" then return ← bindingHint true arg
    if op.text == "-" || (projecting && op.text == "edit") then return ← bindingType arg
  | _ => pure ()
  return "word"

def canBeNegative (e : Expr) : Compile Bool :=
  return (← get).shapes.canBeNegative (← bindingHint true e)

end Expressions

def bindingType := bindingHint false

/-- An implicit assignment can give a slot its type even when an earlier
    raw instruction writes it. Core checks occupancy at each use. -/
def assignmentPlace (n : Token) (e : Expr) : Compile String := do
  let s ← get
  if s.logical.isSome && !s.cursor.hasPlace n.text then bindLocal n (← bindingType e)
  else writablePlace n

end Vive.Surface.Frame
