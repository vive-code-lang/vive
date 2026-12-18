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
  value (e : Expr) (dest : Option String := none) (expected : Option String := none) : Compile String
  callResults (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none) (test? : Option TestedCall := none) : Compile (Array String)

def Evaluator.word (eval : Evaluator) (e : Expr) (expected : Option String := none) : Compile String := do
  let x ← eval.value e none expected
  if (← placeType x).any (← get).shapes.boolean then boolWord e.site x else pure x

/-- Word inputs take the completed value. Keep each operation in
    its operand domain, then widen if every value fits. -/
def Evaluator.wordInput (eval : Evaluator) (e : Expr) : Compile String :=
  match wordConstant? e with
  | some n => pure (toString n)
  | none => eval.word e (some "word")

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
  let src ← if expected.isNone && needsNumberSlot e then
      let ty ← numberType e
      if (← get).shapes.isScalar ty then eval.value e (some (← freshSlot ty))
      else eval.value e
    else eval.value e none expected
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

def computedOperands (s : State) :=
  (operandHints s (bindingHint true)).toOperandContext

private def booleanPeer (e other : Expr) (dest : Option String) (peer : Compile String) :
    Compile (Option (String × Core.IntDomain)) := do
  let hints := computedOperands (← get)
  let some name ← hints.booleanType? other peer (Option.join <$> dest.mapM placeType) | return none
  let some ty := (← get).shapes.scalar? name | return none
  if ty.intDomain?.isNone then return none
  let some domain := (scalarFit .boolean ty false).promotion? |
    booleanError e dest name
  return some (name,domain)

def Evaluator.atWidth (eval : Evaluator) (e : Expr) (ty : String) : Compile String := do
  if resultCall e || (e matches .literal ..) then return ← eval.numberInput e false (some ty)
  if e matches .name .. then
    let h := operandContext (← get)
    if h.shapes.isWord ty && (h.declared e).any h.shapes.isWord then return ← eval.numberInput e
  return ← eval.value e (some (← freshSlot ty))

def Evaluator.intOperand (eval : Evaluator) (e other : Expr) (dest saved : Option String := none) : Compile String := do
  let resolve := fun t : Token => do numericConstructor? {t with text := ← callAt t}
  if let some n ← (← get).shapes.immediate? resolve nameType e other (saved.map placeType) then
    return toString n
  let target := Option.join <$> dest.mapM placeType
  if let some n ← wordPeer? resolve e other (numberType other) then
    return toString n
  -- Keep a direct array field in place when both operands are reads.
  -- An effectful operand still observes the ordinary evaluation order.
  if (e matches .field ..) && !mayEdit other then
    let s ← get
    if let some t := s.calls.arrayField? s.shapes s.types s.path e then
      return ← resolveOperand t (required := false)
  let peer := do
    if let some ty := (← saved.mapM placeType).join then return ty
    numberType other
  if booleanSyntax e then return ← eval.word e ((← booleanPeer e other dest peer).map Prod.fst)
  if let some ty ← (computedOperands (← get)).peerType? e other peer target then
    return ← eval.atWidth e ty
  if let some n := negatedInteger? e then
    if (← dest.mapM integerType?).join.isSome ||
        (!integerAtom other && (← isFixedInteger (← peer))) then
      return "-" ++ toString n
    return ← eval.word e (dest.map fun _ => "word")
  readNumber eval e none fun src => do
    let some (ty,domain) ← booleanPeer e other dest peer | boolWord e.site src
    promoteInteger e.site src ty domain

def Evaluator.pair (eval : Evaluator) (lhs rhs : Expr) (dest : Option String := none) (compared := false)
    (shifted := false) (ready expected : Option String := none) : Compile (String × String) := Observe.group do
  let first := fun value => do
    let slot ← match ready with
      | some x => pure (x,false)
      | none => inputSlot value (mayEdit rhs)
    holdBefore lhs slot rhs
  let source := ready.elim lhs fun name => Expr.name (lhs.site.token name)
  let peer := if shifted then none else some rhs
  let target := do return (← dest.mapM placeType).join <|> expected
  let solved ←
    letI := operandLift (lhs.site.token "")
    (computedOperands (← get)).contextualScalar? source peer target compared
  if let some ty := solved then
    let input : Expr → Compile String := fun e => do
      let src ← eval.atWidth e ty
      if ty == "bool" then boolWord e.site src else pure src
    let l ← first (input lhs)
    return (l, ← if shifted then eval.numberInput rhs else input rhs)
  if shifted then
    let l ← first (eval.intOperand lhs lhs dest)
    return (l, ← eval.numberInput rhs)
  -- Comparisons take their integer domain from an operand. A typed
  -- arithmetic destination can supply it without storing either literal.
  if compared then
    if let some e ← (operandContext (← get)).unresolved? [lhs,rhs] then
      problem (e.site.token ".") ".(...) needs an expected operand type. Name one type in this comparison"
  if (compared || dest.isNone) && signedLiterals lhs rhs then
    let first ← eval.value lhs (some (← freshSlot "i64"))
    return (first, ← eval.intOperand rhs lhs (some first))
  let input := fun (e other : Expr) saved => do
    if compared && (e matches .name .. | .field .. | .index ..) then
      let env ← get
      let ty ← bindingType e
      if ← env.shapes.wordTest (fun _ => pure ty) e other then return ← eval.wordInput e
      if (env.calls.comparableProduct? env.shapes ty).isSome then
        return ← eval.value (.unary (e.site.token "&") e)
    eval.intOperand e other dest saved
  let l ← first (input lhs rhs none)
  return (l,← input rhs lhs (some l))

def Evaluator.operands (eval : Evaluator) (args : Array Expr)
    (operand : Nat → Expr → Compile String := fun _ => eval.wordInput) : Compile (Array String) := Observe.group do
  let last ← lastInputEdit args id
  args.mapIdxM fun i arg => do hold arg (← inputSlot (operand i arg) (i < last))

/-- Interpret a set subject's canonical encoding after evaluating it in
    its own type. Sign extension puts negative values above all bytes. -/
def Evaluator.memberInput (eval : Evaluator) (subject : Expr) (typed := false)
    (width : Option String := none) : Compile String := do
  let x ← if let some ty := width then eval.value subject (some (← freshSlot ty)) else eval.numberInput subject
  if !typed && (← placeType x).any (← get).shapes.fixedInteger then return ← promoteInteger subject.site x "word" .word
  return x

/-- Only the subject can edit state. Reduce each member to a constant
    before testing it in the subject's signed or unsigned domain. -/
def Evaluator.memberInputs (eval : Evaluator) (args : Array Expr) : Compile (Bool × String × Array String) := Observe.group do
  let subject := args[0]!
  let signed := args.size > 1 && (← get).shapes.signedInteger (← numberType subject)
  let x ← if signed then eval.numberInput subject else eval.memberInput subject
  let state ← get
  let scope := state.calls.memberScope state.shapes (declaresLocal state.localCalls) (state.logical.arithmetic.word == .wrapping)
  let members ← (args.extract 1 args.size).mapM fun e => do
    let v ← StaticWord.setMember scope state.cursor.path e
    if !signed && v < 0 then problem (e.site.token "") "a negative set member needs a signed subject"
    return toString v
  return (signed,x,members)

/-- A guard falls through on success. A branch names both continuations. -/
def Evaluator.directMembership? (eval : Evaluator) (t : Token) (args : Array Expr)
    (edge : List String) : Compile Bool := do
  let (hit,miss) := match edge with
    | ["->",yes,no] => (some yes,["else",no])
    | refusal => (none,refusal)
  if t.text == "in []" then
    let (signed,x,members) ← eval.memberInputs args
    testSet t.toSite signed x members hit edge
    return true
  if t.text == "in bytes" then
    let #[subject,.name literal] := args | problem t "expected a byte literal"
    byteSet t.toSite (← eval.memberInput subject) literal hit miss edge
    return true
  let (some inclusive, #[subject,low,high]) := (inclusiveRange? t.text,args) | return false
  let between := fun typed x lo hi => do
    let test ← memberTest t.toSite typed
    if typed || lo != "0" then test "le" lo x miss
    test (if inclusive then "le" else "lt") x hi edge
  let h := operandHints (← get) (bindingHint true)
  match ← h.interval subject low high numberType with
  | .constants lo hi =>
    let x ← eval.memberInput subject
    if lo > wordMax then problem (low.site.token "") "integer does not fit in a word"
    if hi > wordMax then problem (high.site.token "") "integer does not fit in a word"
    if hi < lo || (hi == lo && !inclusive) then emptySet t.toSite x edge
    else between false x (toString lo) (toString hi)
  | .values typed widths anchor =>
    let vs ← eval.operands args fun i arg => do
      if i > 0 && integerAtom arg then
        if let some x := anchor then return ← eval.intOperand arg x
      eval.memberInput arg typed widths[i]!
    between typed vs[0]! vs[1]! vs[2]!
  return true

private def Evaluator.testLeaf (eval : Evaluator) (e : Expr) (yes no : String) : Compile Unit := do
  if let .call t args := e then
    if ← eval.directMembership? t args ["->",yes,no] then return
  if let .binary t lhs rhs := e then
    if let some cmp := comparison? t.text then
      let (a,b) ← eval.pair lhs rhs none true
      let (op,x,y) ← predicateOperands e cmp a b
      Observe.test t.text false a b (some yes) (some no)
      emit t.toSite [op,x,y,"->",if cmp.reversed then no else yes,if cmp.reversed then yes else no]
      return
  let x ← eval.conditionInput e
  Observe.test ">" false x "0" (some yes) (some no)
  emit e.site ["lt","0",x,"->",yes,no]

def Evaluator.branch (eval : Evaluator) (e : Expr) (yes no : String) : Compile Unit :=
  walk e yes no []
where
  walk (e : Expr) (yes no : String) (pending : List (Compile Unit)) : Compile Unit :=
    let finish := do
      eval.testLeaf e yes no
      for next in pending do next
    match e with
    | .unary {text := "!", ..} arg => walk arg no yes pending
    | .binary t lhs rhs =>
      if shortCircuitOp t.text then do
        let right ← freshLabel
        let next := do
          mark t.toSite right
          walk rhs yes no []
        if t.text == "&&" then walk lhs right no (next :: pending)
        else walk lhs yes right (next :: pending)
      else finish
    | _ => finish

/-- Select the requested words under negation and short-circuit operators.
    Boolean receivers select one or zero. -/
def Evaluator.selectWord (eval : Evaluator) (e : Expr) (dest : Option String) (yes no : String)
    (boolean := false) : Compile String := do
  if let .unary {text := "!", ..} arg := e then
    return ← eval.selectWord arg dest no yes boolean
  if let .binary t lhs rhs := e then
    if let some cmp := comparison? t.text then
      let (a,b) ← eval.pair lhs rhs none true
      let out ← resultPlace dest
      selectValue e t.text cmp out a b yes no boolean
      return out
  if predicateSyntax e then
    let out ← resultPlace dest
    let put := assignChoice e.site out boolean
    choose e.site (eval.branch e) (put yes) (put no)
    return out
  let x ← eval.conditionInput e
  let out ← resultPlace dest
  selectValue e ">" ⟨.lt,true,false⟩ out x "0" yes no boolean
  return out

/-- A predicate can select literal outcomes directly in the receiver.
    Nominal integer results require the caller to name the conversion. -/
def Evaluator.booleanValue (eval : Evaluator) (e : Expr) (dest expected : Option String) (explicit := false) : Compile String := do
  let ty := ((← dest.mapM placeType).join <|> expected).getD "word"
  let shapes := (← get).shapes
  let scalar := shapes.scalar? ty
  if !explicit && scalar.any shapes.booleanNeedsConstructor then booleanError e dest ty
  if let .boolean s b := e then return ← assignBoolean s dest b
  let some form := scalar.bind PredicateForm.ofScalar? | eval.selectWord e dest "1" "0"
  let dst ← dest.elim (freshSlot ty) pure
  match form with
  | .literals =>
    if scalar matches some .boolean then return ← eval.selectWord e (some dst) "1" "0" true
    choose e.site (eval.branch e) (assignBoolean e.site (some dst) true) (assignBoolean e.site (some dst) false)
  | .bits => emit e.site ["int.bits",dst,← eval.selectWord e none "1" "0"]
  return dst

/-- Rebuild the selectors on the computed slot, from the receiver out. -/
private def selectFrom (slot src : Expr) (keys : List Token := []) : Expr :=
  let finish (base : Expr) := keys.foldl Expr.field base
  match src with
  | .field base key =>
    if Callables.projectsWindow src then finish (.field slot key)
    else selectFrom slot base (key::keys)
  | .index base site index =>
    finish (.index (if Callables.projectsWindow src then slot else selectFrom slot base []) site index)
  | .window base site start count => finish (.window (selectFrom slot base []) site start count)
  | .unary op arg => finish (.unary op (selectFrom slot arg []))
  | _ => finish slot

/-- A literal byte argument needs a descriptor when later selectors
    refer to its extent or address. Reuse any existing result place. -/
def Evaluator.valuePlace (eval : Evaluator) (e : Expr) : Compile String := do
  let value ← eval.value e none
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
  return selectFrom (.name (first.site.token slot)) e

def Evaluator.prepareSelection (eval : Evaluator) (e : Expr) : Compile Expr :=
  (producer? e).elim (pure e) (fun src => eval.selectProducer e src)

/-- Use the receiving width for literals. Calls can infer a missing type
    from the conversion, but publish only after producing a value. -/
def Evaluator.convertInteger (eval : Evaluator) (site : Site) (e : Expr) (ty : String)
    (dest expected : Option String) : Compile String := do
  unless ← (computedOperands (← get)).checkedPayload ty e do
    return ← scalarResult site ty dest expected fun dst =>
      discard <| if booleanSyntax e then eval.booleanValue e (some dst) none true else eval.value e (some dst)
  if e matches .name .. | .field .. | .index .. then
    if (← bindingType e) == ty then return ← eval.value e dest expected
  let hint := if (e matches .call ..) && !predicateSyntax e then some ty else none
  let src ← eval.numberInput e false hint
  if dest.isNone && expected.getD ty == ty && (← placeType src) == some ty then return src
  scalarResult site ty dest expected fun dst => castInto site dst src

def Evaluator.input (eval : Evaluator) (e : Expr) (ty : Option String) (expected : Option String := none) : Compile String := do
  if ty == some "word" then return ← eval.word e expected
  if let some t := ty then
    if let some path ← sharedSequence? e (·.storageType? t) eval.coordinateInput then return path
    if let some view ← inputView? e t (computedOperands <$> get) declaredByteType? then
      return ← eval.value e (some (← freshSlot (← initialType view e)))
    if ← (operandContext (← get)).needsInputSlot e t then
      return ← eval.value e (some (← freshSlot t))
  eval.value e none expected

/-- Borrow a named descriptor or capture a computed row in its own slot. -/
private def Evaluator.byteTableRow (eval : Evaluator) (e : Expr) : Compile String := do
  let some row := ByteTable.rowValue? e (← declaredByteType? e)
    | eval.word e (some "bytes")
  let dst ← freshSlot (← initialType "bytes" row)
  eval.value row (some dst) (some "bytes")

/-- A written type and a known destination select the same numeric conversion. -/
def Evaluator.convertNumber (eval : Evaluator) (t : Token) (args : Array Expr) (ty : String)
    (dest expected : Option String) : Compile String := do
  let #[a] := args | problem t "numeric conversion expects one argument"
  let a := filledValue a false ""
  let shapes := (← get).shapes
  let kind := shapes.scalar? ty
  if kind == some .word then
    if let some dst := dest then
      if let some target := (← placeType dst).filter shapes.narrowsWord then
        let s ← get
        let arg := (s.writtenOperand? a).getD "value"
        conversionError t dst target s!"'{t.text}' returns an unsigned word" s!"{t.text}({arg})"
  if let some precision := kind.bind shapes.floatSpelling? then
    return ← scalarResult t.toSite ty dest expected fun dst => do
      if ← (operandContext (← get)).untypedFloat a then
        discard <| eval.value a (some dst)
      else discard <| toFloat t.toSite precision (← eval.numberInput a) (some dst)
  return ← eval.convertInteger t.toSite a ty dest expected

def Evaluator.contextual? (eval : Evaluator) (t : Token) (args : Array Expr)
    (context dest : Option String) : Compile (Option String) := do
  let direct := contextualConstructor t.text
  let st ← get
  if t.text == "." then
    if let some ty := context.filter (fun ty => (st.shapes.bitType? ty).isSome) then
      return ← eval.convertNumber t args ty dest context
  let bare? := if direct then none else contextualCase? st.shapes t context
  if bare?.isSome then
    match st.calls.checkCase st.logical.qualifier t (declaresLocal st.localCalls t.text) with
    | .error why => problem t why
    | .ok misses => modify fun s => {s with missingCalls := misses.reverseAux s.missingCalls}
  else unless direct do
    if t.isConstructor && t.text.front == '.' then
      let tag := t.text.drop 1
      problem t s!".{spellName tag}(...) needs an expected variant with a '{tag}' case"
    return none
  construct? (eval.value · ·) eval.byteTableRow (bindingHint true) t args context dest bare?

def Evaluator.callResult? (eval : Evaluator) (t : Token) (args : Array Expr)
    (context dest : Option String) (target : Option String := none) :
    Compile (Option String) := do
  if let some call ← resolveCall? t args true target then
    -- A declared destination already contributes its type to inference.
    let hint := if dest.isSome then none else context
    let results ← eval.callResults call (dest.map fun n => #[Destination.place n]) hint
    match results.toList with
    | [] => return some ""
    | [result] => return some result
    | _ => problem t "bind the result places together"
  construct? (eval.value · ·) eval.byteTableRow (bindingHint true) t args context dest

/-- An assignment supplies a place. A consuming parameter receives a
    fresh result directly, using its declared type as context. -/
def Evaluator.application? (eval : Evaluator) (e : Expr) (hint dest : Option String) : Compile (Option String) := do
  match e with
  | .call t args =>
    let context := (← dest.mapM placeType).join <|> hint
    if let some x ← eval.contextual? t args context dest then return some x
    eval.callResult? t args context dest
  | _ => return none

end Vive.Surface.Frame.Expressions
