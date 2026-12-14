-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.ByteTable
import Vive.Surface.Frame.Expressions.Capture
import Vive.Surface.Frame.Family.StaticWord

/-! Evaluate typed operands, predicates and applications in source order. -/

namespace Vive.Surface.Frame.Expressions

structure TestedCall where
  accepted : String
  refused : String

inductive Destination where
  | temporary
  | place (name : String)
  | bind (token : Token) (lexical : Bool)

/-- Lowering a value can invoke a procedure. Its operands can themselves
    be values or calls. These two callbacks tie the recursion in Lower. -/
structure Evaluator where
  value (e : Expr) (dest : Option String := none) (expected : Option String := none)
    (checked := false) : Compile String
  callResults (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none) (test? : Option TestedCall := none) : Compile (Array String)

def Evaluator.word (eval : Evaluator) (e : Expr) (dest : Option String := none) (expected : Option String := none) : Compile String := do
  let result ← eval.value e dest expected
  if dest.isSome || !(← isBoolean (some result)) then return result
  boolWord e.site result

/-- Word inputs take the completed value. Keep each operation in
    its operand domain, then widen if every value fits. -/
def Evaluator.wordInput (eval : Evaluator) (e : Expr) : Compile String :=
  match wordConstant? e with
  | some n => pure (toString n)
  | none => eval.word e none (some "word")

/-- A predicate can produce a word directly. Other inputs must supply a
    Boolean value, including the result of a specialized call. -/
def Evaluator.conditionInput (eval : Evaluator) (e : Expr) : Compile String := do
  if booleanSyntax e then return ← eval.wordInput e
  let src ← eval.value e none (some "bool")
  let ty := (← placeType src).getD "word"
  let shapes := (← get).shapes
  unless shapes.boolean ty do
    let hint := if shapes.isInteger ty then " Compare it with zero using != 0 or == 0." else ""
    syntaxP <| parseError (e.site.token src) "S_TYPE" s!"Expected a bool condition, found {ty}.{hint}"
  boolWord e.site src

/-- A storage coordinate can be signed. Evaluate the entire index
    before requiring a nonnegative word for the access. -/
def Evaluator.coordinateInput (eval : Evaluator) (e : Expr) : Compile String := do
  let src ← eval.wordInput e
  unless (← placeType src).any (← get).shapes.fixedInteger do return src
  let dst ← freshWord
  castInto e.site dst src
  return dst

/-- Read a scalar loan at its own width before promoting a Boolean. -/
@[inline] private def readNumber (eval : Evaluator) (e : Expr)
    (expected : Option String) (boolean : String → Compile String) : Compile String := do
  let src ← eval.value e none expected
  let some ty ← placeType src | return src
  if ty == "word" then return src
  let s ← get
  match s.shapes.scalar? ty with
  | some .boolean => boolean src
  | some _ => return src
  | none =>
    let some elem := (s.calls.storageType? ty).bind s.shapes.scalarReferent? | return src
    let out ← freshSlot elem
    emit e.site ["dup",out,src]
    if s.shapes.boolean elem then boolean out else pure out

def Evaluator.numberInput (eval : Evaluator) (e : Expr) (promoteBool := true)
    (expected : Option String := none) : Compile String :=
  readNumber eval e expected fun src => if promoteBool then boolWord e.site src else pure src

private def booleanError (e : Expr) (dest : Option String) (ty : String) : Compile α := do
  let arg := if let .boolean _ b := e then toString b else "predicate"
  conversionError (e.site.token arg) (dest.getD anonymousResult) ty "The value has type bool" arg

private def booleanPeer (e other : Expr) (dest : Option String) (peer : Compile String) :
    Compile (Option (String × Core.IntDomain)) := do
  let hints := operandContext (← get)
  let some name ← hints.booleanType? other peer (Option.join <$> dest.mapM placeType) | return none
  let some ty := (← get).shapes.scalar? name | return none
  if ty.intDomain?.isNone then return none
  let some domain := (scalarFit .boolean ty false).promotion? |
    booleanError e dest name
  return some (name,domain)

def Evaluator.intOperand (eval : Evaluator) (e other : Expr) (dest saved : Option String := none) : Compile String := do
  let resolve := fun t : Token => do numericConstructor? {t with text := ← callAt t}
  if let some n ← (← get).shapes.immediate? resolve nameType e other then return toString n
  if let some n := wordConstant? e then
    unless contextualInteger other || (wordConstant? other).isSome do
      if (← numberType other) == "word" then return toString n
  -- Keep a direct array field in place when both operands are reads.
  -- An effectful operand still observes the ordinary evaluation order.
  if (e matches .field ..) && !mayEdit other then
    if let some (base, fields) := placePath e then
      let place ← resolveOperand {base with text := ".".intercalate (base.text :: fields)} (required := false)
      if let some (.array ..) := (← placeType place).bind (← get).calls.comparableSequence? then
        return place
  let peer := do
    if let some ty := (← saved.mapM placeType).join then return ty
    numberType other
  if booleanSyntax e then return ← eval.word e none ((← booleanPeer e other dest peer).map Prod.fst)
  if let some ty ← (operandContext (← get)).peerType? e other peer (Option.join <$> dest.mapM placeType) then
    if resultCall e then return ← eval.numberInput e false (some ty)
    return ← eval.value e (some (← freshSlot ty))
  if let some n := negatedInteger? e then
    if (← dest.mapM integerType?).join.isSome ||
        (!integerAtom other && (← isFixedInteger (← peer))) then
      return "-" ++ toString n
    return ← eval.word e none (dest.map fun _ => "word")
  readNumber eval e none fun src => do
    let some (ty,domain) ← booleanPeer e other dest peer | boolWord e.site src
    promoteInteger e.site src ty domain

def Evaluator.pair (eval : Evaluator) (lhs rhs : Expr) (dest : Option String := none) (compared := false)
    (mixed := false) (shifted := false) : Compile (String × String) := Observe.group do
  if shifted then
    let l ← holdBefore lhs (← eval.intOperand lhs lhs dest) rhs
    return (l, ← eval.numberInput rhs)
  -- Comparisons take their integer domain from an operand. A typed
  -- arithmetic destination can supply it without storing either literal.
  if (compared || dest.isNone) && signedLiterals lhs rhs then
    let first ← eval.value lhs (some (← freshSlot "i64"))
    return (first, ← eval.intOperand rhs lhs (some first))
  let input := fun (e other : Expr) saved => do
    if compared then
      if ← (← get).shapes.wordTest bindingType e other then return ← eval.wordInput e
      if e matches .name .. | .field .. | .index .. then
        let env ← get
        if (env.calls.comparableProduct? env.shapes (← bindingType e)).isSome then
          return ← eval.value (.unary (e.site.token "&") e)
    eval.intOperand e other dest saved
  let l ← holdBefore lhs (← input lhs rhs none) rhs
  if mixed && (rhs matches .field .. | .index ..) then
    let ty ← placeType l
    if ty == some "word" then return (l,← eval.wordInput rhs)
    return (l,← eval.word rhs none ty)
  return (l,← input rhs lhs (some l))

def Evaluator.operands (eval : Evaluator) (args : Array Expr)
    (operand : Expr → Compile String := eval.wordInput) : Compile (Array String) := Observe.group do
  let last ← lastInputEdit args id
  let mut values := #[]
  for arg in args do
    values := values.push (← hold arg (← operand arg) (values.size < last))
  return values

/-- Interpret a set subject's canonical encoding after evaluating it in
    its own type. Sign extension puts negative values above all bytes. -/
def Evaluator.memberWord (eval : Evaluator) (subject : Expr) : Compile String := do
  let x ← eval.numberInput subject (expected := if negativeAtom subject then none else some "word")
  if (← placeType x).any (← get).shapes.fixedInteger then return ← promoteInteger subject.site x "word" .word
  return x

/-- Only the subject can edit state. Reduce each member to a constant
    before testing it in the subject's signed or unsigned domain. -/
def Evaluator.memberInputs (eval : Evaluator) (args : Array Expr) : Compile (Bool × String × Array String) := Observe.group do
  let subject := args[0]!
  let signed := args.size > 1 && (← get).shapes.signedInteger (← numberType subject)
  let x ← if signed then eval.numberInput subject else eval.memberWord subject
  let state ← get
  let scope := state.calls.memberScope state.shapes state.localCalls.contains (state.logical.arithmetic.word == .wrapping)
  let members ← (args.extract 1 args.size).mapM fun e => do
    let v ← StaticWord.setMember scope state.cursor.path e
    if !signed && v < 0 then problem (e.site.token "") "a negative set member needs a signed subject"
    return toString v
  return (signed,x,members)

/-- A guard falls through on success. A branch names both continuations. -/
def Evaluator.directMembership? (eval : Evaluator) (t : Token) (args : Array Expr)
    (edge : List String) (negated := false) : Compile Bool := do
  let (hit,miss) := match edge with
    | ["->",yes,no] => (some yes,["else",no])
    | refusal => (none,refusal)
  if t.text == "in []" then
    let reject := if negated then miss[1]? else none
    if negated && (args.size == 1 || reject.isNone) then return false
    let (signed,x,members) ← eval.memberInputs args
    if let some label := reject then compareMembers t.toSite signed x members label
    else testSet t.toSite signed x members hit edge
    return true
  if negated then return false
  if t.text == "in bytes" then
    let #[subject,.name literal] := args | problem t "expected a byte literal"
    byteSet t.toSite (← eval.memberWord subject) literal hit miss edge
    return true
  let (some inclusive, #[subject,low,high]) := (inclusiveRange? t.text,args) | return false
  let some (lo,hi) ← (← get).shapes.constantBounds? low high (numberType subject) | return false
  let x ← eval.memberWord subject
  if lo > wordMax then problem (low.site.token "") "integer does not fit in a word"
  if hi > wordMax then problem (high.site.token "") "integer does not fit in a word"
  if hi < lo || (hi == lo && !inclusive) then emptySet t.toSite x edge
  else
    if lo != 0 then emit t.toSite (["lt",toString (lo-1),x] ++ miss)
    emit t.toSite (["le",x,toString (if inclusive then hi else hi-1)] ++ edge)
  return true

def Evaluator.branch (eval : Evaluator) (e : Expr) (yes no : String)
    (parent : Option (BooleanContext String) := none) : Compile Unit := do
  let route := (← get).observed.map fun _ => parent.getD (.result yes no)
  match e with
  | .call t args =>
    if ← eval.directMembership? t args ["->",yes,no] then return
    if let some inclusive := inclusiveRange? t.text then
      let types ← args.mapM numberType
      let shapes := (← get).shapes
      let peer? := shapes.intervalPeer? args types
      let capture := fun (i : Nat) => do
        let dst ← freshSlot (intervalType peer? args[i]! types[i]!)
        discard <| eval.word args[i]! (some dst)
        return dst
      let x ← if peer?.isNone && shapes.fixedInteger types[0]! then eval.memberWord args[0]! else capture 0
      let bound := fun (i : Nat) =>
        if peer?.isSome && integerAtom args[i]! then eval.intOperand args[i]! args[0]! (some x) else capture i
      let lo ← bound 1
      let hi ← if peer?.isSome then bound 2 else eval.wordInput args[2]!
      let (cmp,l,r) ← predicateOperands t.toSite ⟨.le,false,false⟩ lo x
      emit t.toSite [cmp,l,r,"else",no]
      let (cmp,l,r) ← predicateOperands t.toSite ⟨if inclusive then .le else .lt,false,false⟩ x hi
      return ← emit t.toSite [cmp,l,r,"->",yes,no]
  | .unary t arg =>
    if t.text == "!" then return ← eval.branch arg no yes (route.map .negate)
  | .binary t lhs rhs =>
    if t.text == "&&" || t.text == "||" then
      let right ← freshLabel
      let initial := route.map fun outer =>
        if t.text == "&&" then BooleanContext.both right outer else .either right outer
      if t.text == "&&" then eval.branch lhs right no initial else eval.branch lhs yes right initial
      mark t.toSite right
      return ← eval.branch rhs yes no route
    if let some cmp := comparison? t.text then
      let (a,b) ← eval.pair lhs rhs none true
      let (op,x,y) ← predicateOperands t.toSite cmp a b
      Observe.condition t.text a b route
      emit t.toSite [op,x,y,"->",if cmp.reversed then no else yes,if cmp.reversed then yes else no]
      return
  | _ => pure ()
  let x ← eval.conditionInput e
  Observe.condition "!=" x "0" route
  emit e.site ["eq",x,"0","->",no,yes]

/-- Select the requested literals under negation and short-circuit operators.
    Boolean receivers select one or zero. -/
def Evaluator.selectWord (eval : Evaluator) (e : Expr) (dest : Option String) (yes no : Nat)
    (boolean := false) : Compile String := do
  if let .unary {text := "!", ..} arg := e then
    return ← eval.selectWord arg dest no yes boolean
  if let .binary t lhs rhs := e then
    if let some cmp := comparison? t.text then
      let (a,b) ← eval.pair lhs rhs none true
      let out ← resultPlace dest
      selectValue e.site t.text cmp out a b yes no boolean
      return out
  if predicateSyntax e then
    let out ← resultPlace dest
    let put := fun n : Nat => if boolean then assignBoolean e.site (some out) (n != 0) else assignSlot e.site (some out) (toString n)
    choose e.site (eval.branch e) (put yes) (put no)
    return out
  let x ← eval.conditionInput e
  let out ← resultPlace dest
  selectValue e.site "!=" ⟨.eq,false,true⟩ out x "0" yes no boolean
  return out

/-- A predicate can select literal outcomes directly in the receiver.
    Nominal integer results require the caller to name the conversion. -/
def Evaluator.booleanValue (eval : Evaluator) (e : Expr) (dest expected : Option String) (explicit := false) : Compile String := do
  let target := (← dest.mapM placeType).join <|> expected
  let shapes := (← get).shapes
  if !explicit then
    if let some ty := target.filter shapes.booleanNeedsConstructor then
      booleanError e dest ty
  if let .boolean s b := e then return ← assignBoolean s dest b
  let some ty := target | eval.selectWord e dest 1 0
  let some form := shapes.predicateForm? ty | eval.selectWord e dest 1 0
  let dst ← dest.elim (freshSlot ty) pure
  match form with
  | .literals =>
    if shapes.boolean ty then return ← eval.selectWord e (some dst) 1 0 true
    choose e.site (eval.branch e) (assignBoolean e.site (some dst) true) (assignBoolean e.site (some dst) false)
  | .bits => emit e.site ["int.bits",dst,← eval.selectWord e none 1 0]
  return dst

private def selectFrom (slot : Expr) : Expr → Expr
  | .unary op arg => .unary op (selectFrom slot arg)
  | e@(.field base field) => .field (if Callables.projectsWindow e then slot else selectFrom slot base) field
  | e@(.index base site index) => .index (if Callables.projectsWindow e then slot else selectFrom slot base) site index
  | .window base site start count => .window (selectFrom slot base) site start count
  | _ => slot

/-- A literal byte argument needs a descriptor when later selectors
    refer to its extent or address. Reuse any existing result place. -/
def Evaluator.valuePlace (eval : Evaluator) (e : Expr) : Compile String := do
  let value ← eval.value e
  if Core.ByteLiterals.quoted value then return ← assignSlot e.site (some (← freshSlot "bytes")) value
  return value

/-- Lower the producer once, at its usual operand position. Every
    subsequent projection reads the slot supplied on success. -/
def Evaluator.selectProducer (eval : Evaluator) (e : Expr) (source : Expr × Expr) (writing := false) : Compile Expr := do
  let (producer,first) := source
  if (← (← get).calls.directSelection? declaredByteType? first producer).isSome then return e
  -- Numeric selectors consume an expression directly. A record field
  -- with the same spelling needs the record's addressable result.
  if let .field _ key := first then
    if (EncodingPart.ofName? key.text).isSome then
      if (← encodingType? key (← bindingHint true producer)).isSome then return e
  let slot ← match ← expressionCall? producer with
    | some call => do
      let #[result] ← eval.callResults call (some #[.temporary]) | problem call.target "expected one result in this position"
      pure result
    | none =>
      if (producer matches .window ..) && (writing || (e matches .unary {text := "edit", ..} _)) then
        eval.valuePlace (.unary (producer.site.token "edit") producer)
      else eval.valuePlace producer
  return selectFrom (.name (producer.site.token slot)) e

def Evaluator.prepareSelection (eval : Evaluator) (e : Expr) : Compile Expr :=
  (producer? e).elim (pure e) (fun src => eval.selectProducer e src)

/-- Use the receiving width for literals. Calls can infer a missing type
    from the conversion, but publish only after producing a value. -/
def Evaluator.convertInteger (eval : Evaluator) (site : Site) (e : Expr) (ty : String)
    (dest expected : Option String) (explicit := false) : Compile String := do
  unless (← get).shapes.checkedPayload ty e do
    return ← scalarResult site ty dest expected fun dst =>
      discard <| if booleanSyntax e then eval.booleanValue e (some dst) none true else eval.value e (some dst)
  if e matches .name .. | .field .. | .index .. then
    if (← bindingType e) == ty then return ← eval.value e dest expected
  let hint := if (e matches .call .. | .propagate ..) && !predicateSyntax e then some ty else none
  let src ← eval.numberInput e false hint
  if dest.isNone && expected.getD ty == ty && (← placeType src) == some ty then return src
  if !explicit then
    if let some from_ ← floatType? src then
      problem (site.token ty) s!"expected an integer, found {from_}. Convert explicitly with {ty}(x)?"
  scalarResult site ty dest expected fun dst => castInto site dst src

def Evaluator.payload (eval : Evaluator) (e : Expr) (dst : String) (checked : Bool) : Compile String := do
  if checked then
    if let some ty := (← placeType dst).filter (← get).shapes.isInteger then
      return ← eval.convertInteger e.site e ty (some dst) none
  eval.value e (some dst)

def Evaluator.input (eval : Evaluator) (e : Expr) (ty : Option String) (expected : Option String := none) : Compile String := do
  if ty == some "word" then return ← eval.word e none expected
  if let some t := ty then
    if let some path ← sharedSequence? e t eval.coordinateInput then return path
    if ← isFloatType t then
      if ← (operandContext (← get)).floatSlot e then return ← eval.value e (some (← freshSlot t))
    if !(e matches .name _) && ((← get).shapes.boolean t || (← isFixedInteger t)) then
      return ← eval.value e (some (← freshSlot t))
  eval.value e none expected

/-- Borrow a named descriptor or capture a computed row in its own slot. -/
private def Evaluator.byteTableRow (eval : Evaluator) (e : Expr) : Compile String := do
  let some row := ByteTable.rowValue? e (← declaredByteType? e)
    | eval.word e none (some "bytes")
  let dst ← freshSlot ((← get).initialType "bytes" row)
  eval.word row (some dst) (some "bytes")

def Evaluator.contextual? (eval : Evaluator) (t : Token) (args : Array Expr)
    (context dest : Option String) (checked : Bool) : Compile (Option String) := do
  unless contextualConstructor t.text || (contextualCase? (← get).shapes t context).isSome do return none
  construct? eval.payload eval.byteTableRow (bindingHint true) t args context dest checked

def Evaluator.callResult? (eval : Evaluator) (t : Token) (args : Array Expr)
    (context dest : Option String) (checked : Bool) : Compile (Option String) := do
  if let some call ← resolveCall? t args then
    -- A declared destination already contributes its type to inference.
    let hint := if dest.isSome then none else context
    let results ← eval.callResults call (dest.map fun n => #[Destination.place n]) hint
    match results.toList with
    | [] => return some ""
    | [result] => return some result
    | _ => problem t "bind the result places together"
  construct? eval.payload eval.byteTableRow (bindingHint true) t args context dest checked

/-- An assignment supplies a place. A consuming parameter receives a
    fresh result directly, using its declared type as context. -/
def Evaluator.application? (eval : Evaluator) (e : Expr) (hint dest : Option String)
    (checked := false) : Compile (Option String) := do
  match e with
  | .propagate _ arg => eval.application? arg hint dest true
  | .call t args =>
    let context := (← dest.mapM placeType).join <|> hint
    if let some x ← eval.contextual? t args context dest checked then return some x
    eval.callResult? t args context dest checked
  | _ => return none

end Vive.Surface.Frame.Expressions
