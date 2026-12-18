-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.ChoiceLenders
import Vive.Core.IR.Lanes.Syntax
import Vive.Compiler.Correspondence.Framed.CallResults
import Vive.Compiler.Correspondence.Framed.Copies
import Vive.Compiler.Correspondence.Framed.Constructors
import Vive.Compiler.Correspondence.Framed.Membership

/-! Interpret retained expressions and assignments. Each typed input
    keeps its written term and the coordinates of its indexed path. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site Comparison)
open Surface.Frame (clipped)

private def floatInputType (args : List Input) : Read String := do
  (operandHints (← read) (← get) args).floatInputType args

private def builtin (site : Site) (target : String) (args : List String) (dst : Option String) : Read String := do
  let out ← result dst
  match target, args with
  | "min", [x, y] => effect site "select.lt" [out, x, y, x, y]
  | "max", [x, y] => effect site "select.lt" [out, x, y, y, x]
  | _, _ => effect site target (out :: args)
  return out

/-- Comparing a stored product lends the selected place, including the
    evaluated coordinates of an indexed element. -/
private def comparisonInput (t : Term) : Input :=
  if t.term matches .name .. | .field .. | .index .. then
    {t.toInput with eval := fun out => do
      let ctx ← read
      if (ctx.calls.comparableProduct? ctx.source.environment.shapes (← t.toInput.typeHint)).isSome then
        if let some path := t.path? then
          if let some value ← path.prepare? then return ← value.borrow t.term.site out
        t.borrow t.term.site out
      else t.eval out}
  else t.toInput

private def calculateTerms (t : Token) (lhs rhs : Term) (dst : Option String)
    (expected : Option String := none) : Read String := do
  let (x, y) ← lhs.toInput.pair rhs.toInput dst (Surface.comparison? t.text).isSome
    (Surface.IntegerOp.shift? t.text).isSome
  calculate t x y dst expected

/-- The mask names select codes, independently of any live places. Read
    each tagged condition with the ordinary literal selection and word OR. -/
private def flagMask (t : Token) (terms : List Term) (dst : Option String) : Read String := do
  let book :: members := terms | throw "missing mask family"
  let some name := Surface.Frame.catalogName? book.term | throw "expected a mask family"
  let some group := (← read).source.environment.codes.groupAt? name | throw "unknown mask family"
  let literal := fun (s : Site) (n : Nat) => scalar (.literalAt s n) fun d => put s d (toString n)
  let bit := fun (n : Nat) => do
    unless n < 64 do throw "mask bit is out of range"
    pure (2 ^ n : Nat)
  let mut fixed := 0
  let mut tests := #[]
  if members.isEmpty then
    for (_,n) in group.members do fixed := fixed ||| (← bit n)
  for m in members do
    let (key,test) ← match m.term with
      | .binary {text := ":", ..} (.name key) rhs => pure (key,some {m with term := rhs})
      | e => do
        let some key := e.bareName? | throw "expected a mask member"
        pure (key,none)
    let some n := group.byName[key.text]? | throw "unknown mask member"
    let value ← bit n
    if let some test := test then
      let yes := literal key.toSite value
      let no := literal key.toSite 0
      let choice := Expr.call (key.toSite.token "if word") #[test.term,yes.term,no.term]
      tests := tests.push (scalar choice fun dst => do conditional key.toSite test yes.toInput no.toInput (← result dst))
    else fixed := fixed ||| value
  let mut acc := literal t.toSite fixed
  let op := t.toSite.token "|"
  for choice in tests do
    acc := if acc.term matches .literal _ 0 then choice
      else scalar (.binary op acc.term choice.term) (calculateTerms op acc choice)
  acc.eval dst

/-- Resolve scalar windows before classifying ordered arguments and loans.
    The original spelling remains attached to every sequence argument. -/
def Term.callInput (arg : Term) : Read Input := do
  let some resolve := arg.scalarWindow? | return arg.toInput
  let some value ← resolve | return arg.toInput
  if let .binary label@{text := ":", ..} key _ := arg.term then
    return {value with term := .binary label key value.term}
  return value

private def unaryInput (x : Input) (t : Token) (dst context : Option String) : Read String := do
  let solved ← (operandHints (← read) (← get) [x]).toOperandContext.contextualScalar? x.term none (pure context)
  if solved.isNone && (t.text == "-" || (← (operandContext (← read) (← get)).untypedInteger x.term)) then
    return ← x.number x dst dst
  x.numberInput false solved

private def complement (e : Expr) (t : Token) (input : Term) : Term :=
  let value := contextualScalar e fun expected dst => do
    let context := (← dst.mapM typeOf).join <|> expected
    let a ← unaryInput input.toInput t dst context
    let ty := ((← typeOf a) <|> context).getD "word"
    let shapes := (← read).source.environment.shapes
    let ty := if Surface.Frame.booleanSyntax input.term then "bool" else ty
    let ones ← if shapes.scalar? ty matches some (.var _) then do
        let mask ← temporary ty
        effect t.toSite "int.wrap_sub" [mask,"0","1"]
        pure mask
      else do
        let some d := shapes.integerDomain? ty | throw "expected an integer"
        pure (toString (d.rep.decode (UInt64.ofNat (UInt64.size - 1))))
    let xor := {t with text := "^"}
    if shapes.isWord ty then arithmetic xor a ones dst
    else calculate xor a ones dst (expected := expected)
  {value with hint? := some fun _ => input.toInput.numberType}

private def negative (e : Expr) (t : Token) (input : Term) : Term :=
  let value := contextualScalar e fun expected dst => do
    if let some n := Surface.Frame.decimalAtom? e then
      let ty := (← dst.mapM floatPlace?).join
      if n.isDecimal || ty.isSome then return ← decimal n.toSite e dst
    let context := (← dst.mapM typeOf).join <|> expected
    if let some n := Surface.Frame.negatedInteger? e then
      if let some ty ← liftM ((← read).source.environment.shapes.negativeType? n context) then
        let out ← if let some out := dst then pure out else temporary ty
        return ← put t.toSite (some out) ("-" ++ toString n)
    let v ← unaryInput input.toInput t dst context
    minus t v dst expected
  {value with hint? := some fun _ => do
    if Surface.Frame.negativeAtom e then return "i64"
    return Surface.Frame.arithmeticType (← numberHint (input.toInput.typeHint true))}

private def unaryTerm (e : Expr) (t : Token) (arg : Expr) (input : Term) : Term :=
  if t.text == "edit" then
    let v := scalar e fun dst => do
      if let some (src,ty) ← byteProjection? arg then
        let ty := Core.Ty.bytesOf true ty.packedFormat?
        if src matches .window .. then return ← projectWindow t.toSite (input.element?.getD input.toInput) ty dst
        if let some (p,_) ← arrayField? src then
          return ← p.loan t.toSite input.coordinates (some (← result dst ty.spelling))
        return ← wholeBytes t.toSite src ty dst
      let some w := input.window? | throw "an edit binding requires a window"
      w.open arg.site true dst
    {v with window? := input.window?, sequence? := some (sequencePlace arg input.coordinates),
            indexReads := input.coordinates.map Input.coordinateInput}
  else if e.windowEnd?.isSome || e.bytePosition?.isSome then scalar e fun _ => input.toInput.coordinateInput
  else if t.text == ".." then contextualScalar e fun expected dst => do
    let .literal site 0 := input.term | return ← input.toInput.readAs dst expected
    let some ty := (← dst.mapM typeOf).join <|> expected | throw "..0 needs a destination type"
    let ctx ← read
    let shape ← liftM (ctx.calls.zeroLayout ctx.source.environment.shapes ty)
    zero site.toSite shape dst
  else if t.text == "!" then negation e input
  else if t.text == "~" then complement e t input
  else if t.text == "-" then negative e t input
  else contextualScalar e fun _ dst => do
    match t.text with
    | "&" => input.borrow t.toSite dst
    | "move" => move t.toSite input.term dst
    | other => throw s!"unsupported unary operator '{other}'"

private def named (n : Token) : Term :=
  let e := Expr.name n
  scalar e fun dst => do
    if n.isDecimal then return ← decimal n.toSite e dst
    put n.toSite dst (← name n.text)

private def selectionHint (e : Expr) (ty : String) : Read String := do
  let ctx ← read
  let shapes := ctx.source.environment.shapes
  match e with
  | .field _ key =>
    if (Surface.EncodingPart.ofName? key.text).isSome then
      if (← encodingType? ty).isSome then return "word"
    if let some member := ctx.calls.byteFieldType? ty key then return member
    if let .ok member := shapes.project ty [key.text] then return member
  | .index .. =>
    if let some fmt := (ctx.calls.storageType? ty).bind Core.Ty.packedFormat? then
      return (Surface.Frame.PackedLayout.ofFormat fmt).valueType
    if let some (_,elem) := shapes.indexed? ty then return elem
  | .window .. =>
    if let some (_,target) := ctx.calls.window? ty false then return target
  | .unary {text := "edit", ..} _ =>
    if let some (_,target) := ctx.calls.window? ty true then return target
  | .unary .. => return "ref<" ++ Surface.Frame.unanchored ty ++ ">"
  | _ => pure ()
  return "word"

private def receiver? (e : Expr) (base : Term) : Option (ResultPath Term) :=
  if Surface.Frame.Callables.projectsWindow e || ((e matches .field ..) && Surface.Frame.arithmeticInput base.term) then
    let acquire := fun edit => do
      if edit then
        let base := (← base.path?.bindM (·.prepare? true)).getD base
        let mark := base.term.site.token "edit"
        return some (← (unaryTerm (.unary mark base.term) mark base.term base).eval none)
      return some (← base.eval none)
    some ⟨acquire,fun slot => named (base.term.site.token slot),base.toInput.typeHint true⟩
  else base.path?

/-- A path reads its producer once at the operand position. Selectors
    rebuild the ordinary place reader on that result, including the
    written sites and the original index and bound readers. -/
private def extendPath (ordinary base : Term) (append : Term → Term)
    (select? : Option (String → Term) := none) : Term :=
  match receiver? ordinary.term base with
  | none => ordinary
  | some p =>
    let numeric := match ordinary.term with
      | .field _ key => (Surface.EncodingPart.ofName? key.text).isSome &&
          ((invocation base.term).isSome || Surface.Frame.arithmeticInput base.term)
      | _ => false
    let parentType := base.toInput.typeHint true
    let direct : Read _ := do (← read).calls.directSelection? declaredType? ordinary.term base.term
    -- A further dot cannot open a window or project a numeric call.
    let acquire := if select?.isSome then p.acquire else fun edit => do
      if (← direct).isSome then return none
      if numeric then
        if (← encodingType? (← parentType)).isSome then return none
      p.acquire (edit || (ordinary.term matches .unary {text := "edit", ..} _))
    let path : ResultPath Term := ⟨acquire,select?.getD (append ∘ p.select),parentType⟩
    let input := path.map Term.toInput
    let eval := fun dst => do
      if let some value ← input.prepare? then return ← value.eval dst
      ordinary.eval dst
    let read := scalar ordinary.term eval
    let hint := fun (_ : Bool) => do
      if let some ty ← direct then return ty
      selectionHint ordinary.term (← parentType)
    {ordinary with hint? := some hint, nestedHint? := base.toInput.hintAt?, eval,
                   selectWord := read.selectWord, inspect := read.inspect, resultPath? := some input, path? := some path}

private def markedTerm (t : Token) (arg : Expr) (parent : Term) : Term :=
  let shared := if t.text == "&" then some parent.toInput else none
  let value := unaryTerm (.unary t arg) t arg parent
  let reads := if t.text == "&" then parent.coordinates.map Input.coordinateInput else value.indexReads
  let ordinary := {value with borrowed? := shared, indexReads := reads, nestedHint? := parent.toInput.hintAt?}
  let edit := t.text == "edit" && (clipped arg || (Surface.Frame.Expressions.indexedWindow? arg).isSome)
  let base := if t.text == "&" || edit then parent else ordinary
  extendPath ordinary base fun value => unaryTerm (.unary t value.term) t value.term value

/-- An indexed receiver already occupies the first operand. Use the
    same marked input and coordinate reader as a written loan. -/
def Callee.writtenInputs (c : Callee) (terms : List Term) : Read (List Input) := do
  if !c.indexedMode.isEmpty then
    let first :: rest := terms | throw "missing indexed receiver"
    let site := first.term.site.token c.indexedMode
    let input := markedTerm site first.term first
    return ← (input :: rest).mapM Term.callInput
  terms.mapM Term.callInput

private def floatConversion (site : Site) (ty : String) (arg : Input) (dst : Option String) : Read String := do
  if ← (operandContext (← read) (← get)).untypedFloat arg.term then return ← arg.readAs dst (some ty)
  let x ← arg.numberInput
  let host := (← read).arithmetic.ambient
  let source := (← typeOf x).getD "word"
  if let some source := (← read).source.environment.shapes.floatName? source then
    if source == ty then return ← put site dst x
    if host then return ← ambient site ty ("from_" ++ source) [x] ty dst
    let out ← result dst ty
    effect site "fp.convert" [out,x]
    return out
  let integer := (← read).source.environment.shapes.scalar? source
  unless integer.any Core.Ty.admitsInteger do throw "expected an integer"
  if !host then
    let out ← result dst ty
    effect site "fp.of_word" [out,x]
    return out
  let some domain := integer.bind Core.Ty.intDomain? | throw "expected a concrete ambient conversion"
  let n ← if source == "word" then pure x else do
    let n ← temporary
    effect site "int.bits" [n,x]
    pure n
  ambient site ty (Surface.Frame.floatIntegerLeaf domain.rep) [n] ty dst

private def Input.conversionArg (arg : Input) : Input :=
  match arg.term with
  | .unary {text := "..", ..} (.literal t n) => (numeral t n).toInput
  | .unary {text := "..", ..} atom => {arg with term := atom}
  | _ => arg

private def convertNumber (token : Token) (args : List Input) (ty : String)
    (dst expected : Option String) : Read String := do
  let [arg] := args | throw "expected one numeric conversion input"
  let arg := arg.conversionArg
  let shapes := (← read).source.environment.shapes
  let kind := shapes.scalar? ty
  if kind == some .word && (← dst.mapM typeOf).join.any shapes.narrowsWord then
    throw "word conversion needs an unsigned word destination"
  if let some precision := kind.bind shapes.floatSpelling? then
    return ← receiveNumber token.toSite ty dst expected fun out =>
      discard (floatConversion token.toSite precision arg (some out))
  return ← arg.convertInteger token.toSite ty dst expected

private def application (token : Token) (terms : List Term) (expected dst : Option String) : Read String := do
  let args := terms.map Term.toInput
  let ctx ← read
  let contextual : Read (Option String) := do
    if let some out ← copyBytes? token args dst then return out
    let context := (← dst.mapM typeOf).join <|> expected
    if token.text == "." then
      if let some ty := context.filter (fun ty => (ctx.source.environment.shapes.bitType? ty).isSome) then
        return ← convertNumber token args ty dst context
    if Surface.Frame.contextualConstructor token.text ||
        (Surface.Frame.contextualCase? ctx.source.environment.shapes token context).isSome then
      if let some out ← construct? token terms context dst then return out
    if token.intrinsic "static" then
      let [arg] := args | throw "static expects one decimal expression"
      return ← decimal token.toSite arg.term dst
    return none
  if let some out ← contextual then return out
  let target ← liftM (ctx.targetAt token)
  let resolved := {token with text := target}
  let intrinsic : Read (Option String) := do
    if token.isIntrinsic && args.isEmpty then
      let name := Source.Targets.name target
      if let some query := Source.LayoutQuery.fromCall? name then
        let (_, [ty]) ← liftM (Core.nameArg target) | throw "expected a type argument"
        let out ← result dst
        effect token.toSite query.op [out,ty]
        return out
    if let some op := token.floatIntrinsic? then
      unless args.length == op.arity do throw "incorrect floating operand count"
      let context := (← dst.mapM floatPlace?).join <|> expected.filter (fun ty => (ctx.source.environment.shapes.floatName? ty).isSome)
      let ty ← context.elim (floatInputType args) pure
      let inputs ← inputValues args fun _ arg => arg.pass ty (some ty)
      return ← floatArithmetic token.toSite ty target inputs dst
    if token.intrinsic "maskof" then return ← flagMask token terms dst
    if token.intrinsic "nameof" then
      match args with
      | [arg] => return ← fieldName token.toSite arg.term dst
      | [family,tag] =>
        let some book := Surface.Frame.catalogName? family.term | throw "expected a code family"
        return ← codeName token.toSite book (← tag.wordInput) dst
      | _ => throw "expected a field or a code family and its value"
    if let some (ty,kind) := ctx.source.environment.shapes.bitConstructor? token then
      let [arg] := args | throw "expected one bit payload"
      let arg := arg.conversionArg
      let bits ← if ← floating ty then arg.wordInput else arg.numberInput
      return ← fromRawBits token.toSite ty kind bits dst expected
    if let some kind := if token.isIntrinsic then Surface.ResidentRead.ofName? target else none then
      let (src,ty) ← residentSource kind (args.head?.map (·.term))
      let inputs ← inputValues args.tail
      let fetch := fun out =>
        let args := if kind matches .loan then out :: src :: inputs else src :: inputs ++ [out]
        effect token.toSite target args .propagate
      let st ← get
      if !ctx.source.environment.shapes.isScalar ty then
        let out ← result dst ty
        fetch out
        return out
      let vacant := Surface.Frame.Callables.freshResults dst.toList [] st.newlyDeclared
      return ← receiveNumber token.toSite ty dst expected fun out => do
        if dst != some out || (st.singleVisit && vacant.get out) then
          beginResult token.toSite out ty
          fetch out
        else
          let tmp ← resultSlot token.toSite ty
          fetch tmp
          discard <| put token.toSite (some out) tmp
    if let some ty := ctx.calls.allocationResult? resolved expected then
      let values ← inputValues args
      let out ← result dst ty
      effect token.toSite (Source.Targets.name target) (out :: values) .propagate
      return out
    if token.wordBuiltin then
      return ← builtin token.toSite target (← inputValues args) dst
    if let some ty := ctx.numericConstructor? resolved then
      return ← convertNumber token args ty dst expected
    return none
  if let some result ← intrinsic then return result
  if let some callee ← callee? token (terms.head?.map (·.term)) then
    match ← callee.apply (← callee.writtenInputs terms) (dst.map (fun n => [.place n])) expected with
    | [out] => return out
    | [] => return ""
    | _ => throw "expected one call result"
  if let some out ← construct? resolved terms expected dst then return out
  throw s!"unknown procedure '{target}'"

/-- Resolve the selectors of each cut against the preceding
    descriptor once, keeping the original sites and bound readers. -/
private def receiveWindow (root : Term) (edit : Bool) : Read Term := do
  let some cut := root.element? | return root
  let some w := cut.window? | return root
  unless clipped w.parent do return root
  let w ← w.cutSource edit
  let e := Expr.window w.parent cut.term.site w.start w.count
  let view := {scalar e (w.open e.site false) with window? := some w}
  return (root.term.members id).2.foldl (fun base key =>
    selection (.field base.term key) base none) view

private def valuePlace (site : Site) (value : String) : Read String := do
  if Core.ByteLiterals.quoted value then return ← put site (some (← temporary "bytes")) value
  return value

private def windowTerm (e base : Expr) (root : Term) (site : Site) (i n : Expr)
    (first count : Input) : Term :=
  let parent : Read SequencePlace := do
    if (← heldDescriptor? base).isSome then return ⟨← valuePlace base.site (← root.eval none),[]⟩
    if let some src ← sequencePlace base root.coordinates true then return src
    let (place,keys) ← address base
    return ⟨".".intercalate (place::keys),[]⟩
  let acquire : Option Site → Read String := fun edit => do
    let value ← receiveWindow root edit.isSome
    let some at_ := edit | return ← valuePlace value.term.site (← value.eval none)
    let mark := at_.token "edit"
    (unaryTerm (.unary mark value.term) mark value.term value).eval none
  let window : WindowRead := ⟨base,parent,i,first.coordinateInput,n,count.coordinateInput,acquire,
    root.coordinates.map Input.coordinateInput⟩
  let resolve : Read _ := do bitSlice? ((← read).indexEffects (← get) false) root.toInput first count
  let selected := fun dst => do
    if let some bits ← resolve then return ← bits.eval dst
    if window.entire && !root.coordinates.isEmpty then
      if let some p ← selected? base then
        let calls := (← read).calls
        let target ← dst.bindM typeOf
        if !p.view && (target.bind calls.storageType? matches some (.slice _)) &&
            (calls.indexedLoan? target p.ty false matches some .resident) then
          return ← root.toInput.readAs dst
    window.open site false dst
  {scalar e selected with window? := some window, scalarWindow? := some resolve}

private def rememberLender (e : Expr) (ty : String) : Read String := do
  if let some seen := (← get).lenderTypes? then
    modify fun st => {st with lenderTypes? := some ((e,ty) :: seen)}
  return ty

/-- A producer's declared result can supply type context before the
    ordered reader evaluates its operands. Derive generic evidence
    from the same written and inferred inputs as the call reader. -/
private def callHint (e : Expr) (t : Token) (args : List Input) (producing : Bool) : Read String := do
  if t.floatIntrinsic?.isSome then return ← floatInputType args
  let fallback := do
    if t.text == "[]" then return ← arrayType args
    if let some (ty,.named record) ← constructorType? t none then
      if record.tag.isSome then
        if (← callee? t (args.head?.map Input.term)).isSome then return ← typeFor e
      if record.needsInference then return (← recordItems t.toSite args ty record).1
      if record.tag.isSome then return ty
    typeFor e
  unless producing do return ← fallback
  let some callee ← callee? t (args.head?.map Input.term) | return ← fallback
  let hints := operandHints (← read) (← get) args
  let operands : Read (List Input) := do return (← liftM (callee.arguments args)).actuals
  let captured? := Surface.Frame.LocalCall.lender? (← read).localCalls callee.target.text
  let some ty ← hints.producedType? (← get).scope.names.place captured? callee.signature operands | return ← typeFor e
  rememberLender e ty

private def ownerPlan? (lenderType : Expr → Read String) (e : Expr) (picked ty : String)
    (homes : Surface.Frame.OwnerSlots := []) : Read (Option Surface.Frame.ChoiceLenders) := do
  let prior := (← get).choiceLenders?
  let hints : Surface.Frame.OperandHints Read Expr := ⟨operandContext (← read) (← get),id,lenderType⟩
  modify fun st => {st with lenderTypes? := some []}
  let plan ← hints.choiceLenders? prior e picked ty lenderCall? (temporary ·) homes
  modify fun st => {st with lenderTypes? := none}
  return plan

private def selectValue (lenderType : Expr → Read String) (e : Expr) (site : Site) (test : Term)
    (yes no : Input) (out : String) (kind : Option String) : Read String := do
  let c ← read
  let some ty := kind.filter c.calls.selectsLender | conditional site test yes no out
  let prior := (← get).choiceLenders?
  let lits ← c.calls.literalLenders (← get).scope.names.place ty e
    (Surface.Frame.LocalCall.lender? c.localCalls) producerInputs?
  for lit in lits do
    let slot ← valuePlace site lit
    modify fun s => {s with scope.names.bindings := s.scope.names.bindings.insert lit slot}
  let picked ← if lits.isEmpty then pure out else temporary (← initialType ty e)
  let plan ← ownerPlan? lenderType e picked ty
  let some p := plan | conditional site test yes no out
  modify fun st => {st with choiceLenders? := some p}
  alternatives site test.branch (yes.readArm picked) (no.readArm picked)
  modify fun st => {st with choiceLenders? := prior}
  unless lits.isEmpty do
    modify fun s => {s with scope.names.bindings := lits.foldl (·.erase ·) s.scope.names.bindings}
    return ← put site (some out) picked
  return out

private def invokeTerm (lenderType : Expr → Read String) (e : Expr) (t : Token)
    (args : List Term) : Term :=
  let inputs := args.map Term.toInput
  let nested e := inputs.findSome? (·.hintAt? e)
  if let some (subject, members) := members? t.text inputs then
    decision e (members.decision e t.toSite subject)
  else if t.text == "if word" then
    let hint := do
      let [_,a,b] := inputs | throw "expected a ternary conditional"
      let ty ← ({operandContext (← read) (← get) with valueType? := some lenderType} : Surface.Frame.OperandContext Read).choiceType a.term b.term (a.typeHint true) (b.typeHint true) (← heldDescriptor? e)
      rememberLender e ty
    let receive := fun (expected dst : Option String) => do
      let [test, yes, no] := args | throw "expected a ternary conditional"
      let context := (← dst.mapM typeOf).join <|> expected
      let shapes := (← read).source.environment.shapes
      if context.any shapes.isInteger && !Surface.Frame.contextualInteger e then
        let h := (operandHints (← read) (← get) [yes.toInput,no.toInput]).toOperandContext
        if let some ty ← h.selection? yes.term no.term yes.toInput.numberType no.toInput.numberType context (choice := true) then
          return ← receiveNumber t.toSite ty dst expected fun out =>
            discard (conditional t.toSite test yes.toInput no.toInput out)
      if let some ty := Surface.Frame.choiceHome? shapes (← read).calls context dst e then
        let home ← conditional t.toSite test yes.toInput no.toInput (← temporary ty)
        return ← lendTemporary t.toSite ty home dst
      let out ← if let some slot := dst then pure slot
        else if expected.any shapes.isScalar then temporary (← numberHint hint)
        else temporary (← initialType (← hint) e)
      let kind ← if dst.isSome then pure context else typeOf out
      selectValue lenderType e t.toSite test yes.toInput no.toInput out kind
    let path := ResultPath.mk (fun _ => some <$> receive none none)
      (fun slot => named (e.site.token slot)) hint
    {contextualScalar e receive with hint? := some (fun _ => hint), nestedHint? := nested, path? := some path}
  else
    let receive := application t args
    let acquire := do
      if let some callee ← callee? t (args.head?.map (·.term)) then
        let [out] ← callee.apply (← callee.writtenInputs args) (some [.temporary]) | throw "expected one call result"
        return some out
      return some (← valuePlace e.site (← receive none none))
    let hint := callHint e t inputs
    let bind := fun slot => named (e.site.token slot)
    let path := ResultPath.mk (fun _ => acquire) bind (hint true)
    {contextualScalar e receive with path? := some path, hint? := some hint, nestedHint? := nested}

private def selectNumber (token : Token) (a b : Input) (expected dst ready : Option String) : Read String := do
  let ctx ← read
  let target := token.text
  let readyType ← ready.mapM fun x => do return (x, (← typeOf x).getD "word")
  let inputs := fun ty (input : Input → Read String) => do
    let some (x, source) := readyType | inputValues [a,b] fun _ t => input t
    let x ← match ctx.source.environment.shapes.integerFit (some source) (some ty) with
      | .wider d => promoteInteger a.term.site x ty d
      | _ => pure x
    let reads := [← hold a.term (x,false), ← hold b.term (← input b,false)]
    consumes reads
    return reads.map (·.saved)
  let receiver := (← dst.mapM typeOf).join <|> expected
  let h := (operandHints ctx (← get) [a,b]).toOperandContext
  let selected ← h.selection? a.term b.term a.numberType b.numberType receiver readyType
  if let some ty := selected.filter (· != "word") then
    let s := token.toSite
    let pick := fun x y out => do
      let (op,l,r) ← operands (.binary token a.term b.term) ⟨.lt,target == "min",false⟩ x y
      let test := fun route => let (yes,no) := successors route; effect s op [l,r] (.branch yes no)
      alternatives s test (put s (some out) y) (put s (some out) x)
    if (ctx.source.environment.shapes.floatName? ty).isSome then
      let inputs ← inputs ty fun arg => arg.pass ty (some ty)
      if (← read).arithmetic.ambient then return ← ambient s ty (target ++ "_first") inputs ty dst
      return ← receiveNumber s ty dst expected (pick inputs[0]! inputs[1]!)
    return ← receiveNumber s ty dst expected fun out => do
      let (x,y) ← a.pair b (some out) (ready := ready)
      let x ← if Surface.Frame.immediateNumber a.term && Surface.Frame.immediateNumber b.term then
        put a.term.site (some (← temporary ty)) x else pure x
      let (y,x) ← integerOperands s y x
      pick x y out
  builtin token.toSite target (← inputs "word" Input.wordInput) dst

/-- A framed arithmetic stage keeps the readers built from its written
    operands. The preceding stages form its left operand. -/
private structure InfixOp where
  op : Token
  left : Input
  right : Input

private def InfixOp.context (s : InfixOp) : Read (Surface.Frame.OperandContext Read) := do
  return (operandHints (← read) (← get) [s.left,s.right]).toOperandContext

private def InfixOp.hint (s : InfixOp) (prev : List InfixOp) : Read String := do
  let h ← s.context
  if let some ty ← h.contextualScalar? (.binary s.op s.left.term s.right.term) then return ty
  if s.right.term matches .binary .. then
    if (h.scalarTail? s.left.term s.right.term none Expr.name Expr.literal).isSome then
      return ← s.left.numberType
  let stages := (s :: prev).reverse
  let first := stages.head?.getD s
  stages.foldlM (fun ty k =>
    binaryType k.op k.left.term k.right.term (pure ty) (k.right.typeHint true) k.context) (← first.left.typeHint true)

private def InfixOp.isXor (s : InfixOp) (dst : Option String) (peer : Option Input := none) : Read Bool := do
  if s.op.text != "^" then return false
  (operandContext (← read) (← get)).booleanXor (← dst.mapM typeOf).join s.left.term s.right.term (peer.map Input.term)

private def InfixOp.issue (s : InfixOp) (target : Surface.Frame.InfixReceiver) (ready : Option String) : Read String := do
  match target with
  | .number dst expected =>
    if Surface.Frame.extremum s.op.text then return ← selectNumber s.op s.left s.right expected dst ready
    let (x,y) ← s.left.pair s.right dst false (Surface.IntegerOp.shift? s.op.text).isSome ready expected
    calculate s.op x y dst expected
  | .xor out =>
    let source ← match ready with
      | some x => pure (x,false)
      | none => inputSlot (s.left.pass "bool" (some "bool"))
    let held ← holdBefore s.left.term source s.right.term
    let right ← s.right.pass "bool" (some "bool")
    consumes [held]
    effect s.op.toSite "bool-xor" [out,held.saved,right]
    return out

/-- Allocate contextual receivers outside-in. Complete each prefix and
    account for its read before issuing the next arithmetic operation. -/
private def InfixOp.receive (s : InfixOp) (prev : List InfixOp) (expected dst : Option String) : Read String := do
  if s.right.term matches .binary .. then
    let receiver := (← dst.mapM typeOf).join <|> expected
    let h := operandContext (← read) (← get)
    if let some (last,ops) := h.scalarTail? s.left.term s.right.term receiver named numeral then
      -- Each left slot must survive every command in its right operand.
      let start := (← get).program.commands.size
      let issue := fun (child : InfixOp) dst ty => do
        if let .name n := child.left.term then
          let place ← name n.text
          consumes [{place,saved := place,start}]
        child.issue (.number dst ty) none
      let y ← ops.foldlM (fun y (t,x) => do
        let slot ← issue ⟨t,x.toInput,y⟩ none none
        return (named (t.toSite.token slot)).toInput) last.toInput
      return ← issue {s with right := y} dst expected
  if ← s.isXor dst then
    receiveNumber s.op.toSite "bool" dst expected fun out =>
      discard <| descend s prev [] (.xor out) []
  else
    let widths ← Surface.Frame.infixWidths s.left.term s.context
    descend s prev widths (.number dst expected) []
where
  descend (s : InfixOp) (prev : List InfixOp) (widths : List Surface.Frame.OperandWidth)
      (target : Surface.Frame.InfixReceiver) (later : List (InfixOp × Surface.Frame.InfixReceiver)) : Read String := do
    let complete := do
      later.foldlM (fun x (k,receiver) => k.issue receiver (some x)) (← s.issue target none)
    let child :: tail := prev | complete
    let later := (s,target) :: later
    match target with
    | .xor _ =>
      if child.op.text != "^" then complete
      else descend child tail [] (.xor (← temporary "bool")) later
    | .number dst expected =>
      if ← child.isXor none (if s.op.text == "^" then some s.right else none) then return ← complete
      let ty ← widths.head?.bindM fun w => do
        (← s.context).infixReceiver w s.op s.left.term s.right.term
          s.left.numberType s.right.numberType (Option.join <$> dst.mapM typeOf) expected
      descend child tail widths.tail (.number (← ty.mapM (temporary ·)) none) later

private def numberTerm (op : Token) (a b : Expr) (x y : Term × List InfixOp) : Term × List InfixOp :=
  let stage : InfixOp := ⟨op,x.1.toInput,y.1.toInput⟩
  let value := contextualScalar (.binary op a b) (stage.receive x.2)
  let nested e := stage.left.hintAt? e <|> stage.right.hintAt? e
  ({value with hint? := some fun _ => stage.hint x.2, nestedHint? := nested},stage :: x.2)

/-- Keep the original syntax for each stage while constructing its reader. -/
@[specialize] private def rightSteps {top : Expr} (read_ : (e : Expr) → sizeOf e < sizeOf top → Term)
    (e : Expr) (small : sizeOf e < sizeOf top) (rest : List (Term → Term)) : Term :=
  let start := fun () => rest.foldl (fun v next => next v) (read_ e small)
  match e with
  | .binary op lhs rhs =>
    if Surface.Frame.arithmeticOperator op.text && (lhs matches .name .. | .literal ..) then
      let x := read_ lhs (Nat.lt_trans (by simp_wf; omega) small)
      let finish := fun y => (numberTerm op lhs rhs (x,[]) (y,[])).1
      rightSteps read_ rhs (Nat.lt_trans (by simp_wf; omega) small) (finish :: rest)
    else start ()
  | _ => start ()

private def binary (e : Expr) (t : Token) (lhs rhs : Term) : Term :=
  if let some cmp := Surface.comparison? t.text then
    compareTerms e t cmp ((comparisonInput lhs).pair (comparisonInput rhs) none true)
  else contextualScalar e fun expected dst => calculateTerms t lhs rhs dst expected

private def readOrdered (site : Site) (e : Expr) (args : List Term) (index : Input)
    (dst : Option String) : Read String := do
  let some p := Surface.Frame.orderedField? e | throw "expected an ordered byte layout"
  let some order := args.getLast? | throw "missing byte order"
  let receiver := match args with
    | [src,_] => src
    | _ => match p.source with
      | .name t => named t
      | e => scalar e (projection e)
  let receiver := (← receiver.path?.bindM fun r => r.prepare?).getD receiver
  let src := (← rowReceiver? (receiver.element?.getD receiver.toInput) receiver.term).getD receiver.term
  let src := ((← byteProjection? src).map Prod.fst).getD src
  let base := selection (.field src p.tag) receiver none
  let stride := if index.term.bytePosition?.isSome then 1 else p.layout.bytes
  readPackedField ((← read).indexEffects (← get)) site src base p.layout stride index (some order.toInput) dst

private abbrev FieldSteps := Term × Option ((String → Term) × List Token)

private def selectField (key : Token) (base : Term) :=
  selection (.field base.term key) base none

/-- Keep one computed receiver and the selectors following it. Replaying
    that list avoids composing a new function call at every dot. -/
private def fieldStep (parent : FieldSteps) (f : Expr × Token) : FieldSteps :=
  let fields := parent.2.map fun (start,keys) => (start,f.2::keys)
  let select? := fields.map fun (start,keys) slot => keys.foldr selectField (start slot)
  let value := extendPath (selection f.1 parent.1 none) parent.1 (selectField f.2) select?
  (value,fields <|> value.path?.map fun p => (p.select,[]))

/-- Read a field chain from its receiver outwards. Keep each authored
    expression so the decision and its coordinates use the original sites. -/
@[specialize] private def fieldSteps {top : Expr} (read_ : (e : Expr) → sizeOf e < sizeOf top → Term)
    (e : Expr) (small : sizeOf e < sizeOf top) (rest : List (Expr × Token)) : FieldSteps :=
  match e with
  | node@(.field base k) => fieldSteps read_ base (Nat.lt_trans (by simp_wf; omega) small) ((node,k)::rest)
  | arg => rest.foldl fieldStep (read_ arg small,none)

namespace Forwarded

private abbrev Paths := Option (Token → Surface.Frame.Callables → Expr → Input)

variable (paths? : Paths) (lenderType : Expr → Read String) in
/-- Fold the expression syntax to its value and conditional readings.
    Each binary decision selects which continuation can inspect the next
    term. Arithmetic and calls capture inputs in their written order. -/
private def fold (e : Expr) : Term :=
  match e with
  | .awaitTask op arg =>
    scalar e fun dst => do
      let task ← observation arg
      let [src] := task.results | throw "expected one task result"
      effect op.toSite "unpack" [task.ticket]
      let some out := dst | return src
      if (← typeOf src).any (← read).isScalar then
        return ← (named (op.toSite.token src)).toInput.readAs dst
      publishValue op.toSite src out
      return out
  | .name n => {named n with readPath? := if n.text == ".." then paths?.map (· n) else none}
  | .literal t n => numeral t n
  | .boolean site b => scalar e fun dst => assignBool site dst b
  | .field arg key =>
    let parent := fieldSteps (top := .field arg key) (fun x _ => fold x) arg (by simp_wf; omega) []
    (fieldStep parent (e,key)).1
  | .index arg@(.call t args) site i =>
    let terms := (args.map fold).toList
    let pos := (fold i).toInput
    let ordinary := scalar e (readOrdered site arg terms pos)
    extendPath ordinary (invokeTerm lenderType arg t terms) fun value =>
      selection (.index value.term site i) value (some pos)
  | .index arg site i =>
    let parent := fold arg
    let pos := (fold i).toInput
    extendPath (selection e parent (some pos)) parent fun value =>
      selection (.index value.term site i) value (some pos)
  | .window base site i n =>
    let parent := fold base
    let first := (fold i).toInput
    let count := (fold n).toInput
    extendPath (windowTerm e base parent site i n first count) parent fun value =>
      windowTerm (.window value.term site i n) value.term value site i n first count
  | .unary t arg => markedTerm t arg (fold arg)
  | .binary t lhs rhs =>
    if t.text == ":" then {fold rhs with term := e}
    else if Surface.Frame.shortCircuitOp t.text then
      let sequence := Expr.foldInfix (m := Id) Surface.Frame.shortCircuitOp t lhs rhs
        (fun arg _ => (fold arg,[])) (fun op _ _ x y => (x.1,(op,y.1) :: x.2))
      {shortCircuit e sequence.1 sequence.2 with hint? := some fun _ => pure "bool"}
    else if Surface.Frame.arithmeticOperator t.text then
      (Expr.foldInfix (m := Id) Surface.Frame.arithmeticOperator
        t lhs rhs (fun arg small =>
          (rightSteps (top := .binary t lhs rhs) (fun a _ => fold a) arg small [],[])) numberTerm).1
    else
      let a := fold lhs
      let b := fold rhs
      let hint := fun p =>
        let producing := p || Surface.Frame.arithmeticOperator t.text
        binaryType t lhs rhs (a.toInput.typeHint producing) (b.toInput.typeHint producing)
      {binary e t a b with hint? := some hint}
  | .call t args => invokeTerm lenderType e t (args.map fold).toList
termination_by sizeOf e

/-- Inspect a lender through the same fold and supplied paths as any
    operand. A type hint never enters the choice's value continuation. -/
private def lenderType (paths? : Paths) (e : Expr) : Read String := do
  if let some ty := (← get).lenderTypes?.bind (·.lookup e) then return ty
  (fold paths? typeFor e).toInput.typeHint true

def term (paths? : Paths) := fold paths? (lenderType paths?)

open Surface.Frame (RoleScope StatementInput)

private def child? (o : RoleScope) (k : String) (i : Nat) :=
  ((o.find? k).bind (·.owner? i)).bind (·.roles?)

private def supplies (s o : RoleScope) := ∃ k i, child? o k i = some s

/-- Each token in a supplied path refers to an earlier invocation.
    Following these captured scopes is well founded. -/
private theorem earlier (o : RoleScope) : Acc supplies o := by
  let valid := fun r : Option RoleScope => ∀ s ∈ r, Acc supplies s
  let check := fun lookup : String → Option StatementInput =>
    ∀ k i, valid (((lookup k).bind (·.owner? i)).bind (·.roles?))
  apply @RoleScope.rec
    (Acc supplies)
    (fun i => check i.find?)
    (fun q => ∀ i, valid ((q.bind (·.owner? i)).bind (·.roles?)))
    (fun q => ∀ i, valid ((q.owner? i).bind (·.roles?)))
    (fun q => valid (q.bind (·.roles?))) (fun q => valid q.roles?) valid
  all_goals first
    | intro _ ok
      exact .intro _ fun s ⟨k,i,hit⟩ => ok k i s hit
    | (intros; assumption)
    | simp [valid]

local instance : WellFoundedRelation RoleScope := ⟨supplies,⟨earlier⟩⟩

private def supplied (scope : RoleScope) (e : Expr) : Input :=
  let nested := fun (gap : Token) (_ : Surface.Frame.Callables) (i : Expr) =>
    match gap.part with
    | .argument _ key off =>
      match _h : child? scope key off with
      | some child => supplied child i
      | none => (term none i).toInput
    | _ => (term none i).toInput
  (term (some nested) e).toInput
termination_by scope
decreasing_by exact ⟨key,off,_h⟩

/-- Use the same expression and edit-effect reading as a written
    path. Each nested range selects its argument's captured roles. -/
def path (gap : Token) (calls : Surface.Frame.Callables) (e : Expr) : Input :=
  match calls.rangeScope? gap with
  | some scope => supplied scope e
  | none => (term none e).toInput
end Forwarded

private abbrev paths := some Forwarded.path

def term := Forwarded.term paths

private theorem authored : Forwarded.fold paths (Forwarded.lenderType paths) = term := rfl

def valueType (e : Expr) := (term e).toInput.typeHint

def value (e : Expr) (dst : Option String := none) := (term e).eval dst

/-- Evaluate the live inputs before allocating names for new result
    positions in an assignment or forwarded logical return. -/
def applied? (e : Expr) (dest : Option (List Destination)) (scalarPrefix := false) (yielding := false) : Read (Option (List String)) := do
  let yieldRow := fun roles (invoke : List Destination → Read (List String)) => do
    (operandContext (← read) (← get)).yieldRow? (do return (← get).blockValue?) roles typeOf (temporary ·)
      (fun b => modify fun st => {st with blockValue? := some b})
      (fun slots => List.toArray <$> invoke (slots.toList.map (·.elim .temporary .place)))
      (fun dst src => effect e.site "dup" [dst,src]) (fun dst src => publishValue e.site src dst)
  if let (.awaitTask t arg, some outputs) := (e,dest) then
    let task ← observation arg
    if scalarPrefix && task.results.length == 1 then return none
    unless task.results.length == outputs.length do throw "task result arity"
    effect t.toSite "unpack" [task.ticket]
    let publish := fun (outputs : List Destination) =>
      (outputs.zip task.results).mapM fun (d,src) => do
        if d matches .temporary then return src
        if let .binding key true := d then
          nameLocal key src
          return src
        let dst ← d.allocate ((← typeOf src).getD "word")
        publishValue t.toSite src dst
        return dst
    if yielding then
      let calls := (← read).calls
      let roles : List Surface.Frame.YieldRole ← task.results.mapM fun src => do return {loan := (← typeOf src).any calls.reborrows}
      if let some slots ← yieldRow roles publish then return some slots.toList
    return some (← publish outputs)
  let some (token, args) := invocation e | return none
  let some callee ← callee? token args[0]? | return none
  if scalarPrefix && callee.signature.successResults.length == 1 then return none
  let given ← callee.writtenInputs (args.toList.map term)
  if yielding then
    let roles := (← read).calls.yieldRoles callee.signature
    if let some slots ← yieldRow roles (fun slots => callee.apply given (some slots)) then
      return some slots.toList
  some <$> callee.apply given dest

def applyCall? (e : Expr) (dest : Option (List Destination)) : Read Bool := do
  return (← applied? e dest).isSome

def resultOperand (e : Expr) : Read Expr := do
  unless e matches .field .. | .index .. | .window .. | .unary {text := "&", ..} _ |
      .unary {text := "edit", ..} _ do return e
  return (← (term e).toInput.prepared).term

def lendingSteps (e : Expr) (ty : String) (since : Nat) : Read (List Surface.Frame.Close) := do
  let s ← get
  let hints : Surface.Frame.OperandHints Read Expr := ⟨operandContext (← read) s,id,Forwarded.lenderType none⟩
  hints.lendingSteps lenderCall? e ty since s.scope.closing

def yieldPlan? (e : Expr) (dst : String) (homes : Surface.Frame.OwnerSlots) : Read (Option Surface.Frame.ChoiceLenders) := do
  let some ty := (← typeOf dst).filter (← read).calls.selectsLender | return none
  return (← ownerPlan? (Forwarded.lenderType none) e dst ty homes).filter (!·.slots.isEmpty)

def valueInto (e : Expr) (dst : String) : Read String :=
  (term e).toInput.readAs (some dst)

def wordInput (e : Expr) := (term e).toInput.wordInput

def coordinateInput (e : Expr) := (term e).toInput.coordinateInput

def word (e : Expr) := (term e).toInput.word

def pair (a b : Expr) (compared := false) :=
  let input := if compared then comparisonInput else Term.toInput
  (input (term a)).pair (input (term b)) none compared

def floatPayload (e : Expr) (p : IEEE.Precision) : Read String := do
  let slot ← temporary p.spelling
  let v ← value e (some slot)
  let bits ← temporary
  effect e.site "fp.bits" [bits, v]
  return bits

def packedPair (index e : Expr) (fmt : Option IEEE.Precision) : Read (String × String) := do
  let held ← holdBefore index (← inputSlot (coordinateInput index)) e
  let v ← fmt.elim (wordInput e) (floatPayload e)
  consumes [held]
  return (held.saved,v)

def branch (e : Expr) := (term e).branch

def memberGuard? (arg : Expr) (fail : String) : Read Bool := do
  let .call token args := arg | return false
  let inputs := args.toList.map fun e => (term e).toInput
  let some (subject, members) := members? token.text inputs | return false
  members.test arg token.toSite subject none fail
  return true

private theorem extendPath_inputs (append : Term → Term) :
    (extendPath t b append select?).term = t.term ∧ (extendPath t b append select?).coordinates = t.coordinates ∧
    (extendPath t b append select?).indexReads = t.indexReads := by
  unfold extendPath
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem unary_written : (unaryTerm e t arg input).term = e := by
  unfold unaryTerm
  repeat' first | rfl | split

private theorem fields_append {a b : Expr} (e : Expr)
    (ha : sizeOf e < sizeOf a) (hb : sizeOf e < sizeOf b) (xs ys : List (Expr × Token)) :
    fieldSteps (fun x _ => Forwarded.fold reader hint x) e ha (xs ++ ys) =
      ys.foldl fieldStep (fieldSteps (fun x _ => Forwarded.fold reader hint x) e hb xs) := by
  cases e with
  | field e key =>
    have small : sizeOf e < sizeOf (Expr.field e key) := by simp_wf; omega
    exact fields_append e (Nat.lt_trans small ha) (Nat.lt_trans small hb) ((.field e key,key)::xs) ys
  | _ => simp [fieldSteps,List.foldl_append]
termination_by e

private theorem fieldSteps_eq {top : Expr} (e : Expr) (small : sizeOf e < sizeOf top) :
    (fieldSteps (fun x _ => Forwarded.fold reader hint x) e small []).1 =
      Forwarded.fold reader hint e := by
  cases e with
  | field arg key =>
    rw [fieldSteps,Forwarded.fold.eq_def reader hint (.field arg key)]
    exact congrArg Prod.fst (fields_append arg _ _ [] [(.field arg key,key)])
  | _ => rfl

private theorem written (e : Expr) : (Forwarded.fold reader hint e).term = e := by
  rw [Forwarded.fold.eq_def]
  split <;> try rfl
  all_goals try unfold markedTerm
  all_goals try unfold fieldStep
  all_goals try rw [(extendPath_inputs _).1]
  all_goals try rfl
  all_goals try exact unary_written
  all_goals
    first | unfold binary | unfold invokeTerm
    dsimp only
    repeat' first | rfl | rw [(extendPath_inputs _).1] | split
  all_goals simp_all only [Expr.foldInfix,↓reduceIte]; rfl

theorem term_written (e : Expr) : (term e).term = e := written e

/-- Reading an inferred path preserves its selected expression. -/
theorem forwarded_written (e : Expr) : (Forwarded.path gap calls e).term = e := by
  unfold Forwarded.path
  split
  · rw [Forwarded.supplied]
    exact written e
  · exact written e

private theorem PlacePath.project_indices (p : PlacePath) : (p.project f).coordinates = p.coordinates := by
  cases p <;> rfl

/-- None of the ordinary places carry a computed receiver. -/
private theorem plain_selections {e : Expr} (hit : PlacePath.parse e = some path) :
    (∀ tag, term (.field e tag) = selection (.field e tag) (term e) none) ∧
    (∀ at_ i, term (.index e at_ i) = selection (.index e at_ i) (term e) (some (term i).toInput)) := by
  have selected (x base pos) : (selection x base pos).term = x := rfl
  have plain : (term e).path? = none := by
    cases e with
    | name => rw [←authored,Forwarded.fold.eq_def]; rfl
    | field parent key =>
      rw [PlacePath.parse_field] at hit
      obtain ⟨_,seen,_⟩ := Option.map_eq_some'.mp hit
      rw [(plain_selections seen).1 key]
      rfl
    | index parent site i =>
      obtain ⟨_,seen,_⟩ := Option.map_eq_some'.mp hit
      rw [(plain_selections seen).2 site i]
      rfl
    | _ => cases hit
  constructor
  · intro tag
    rw [←authored,Forwarded.fold.eq_def]
    simp only [fieldStep,fieldSteps_eq]
    simp only [authored]
    cases e <;> first | contradiction |
      simp [extendPath,receiver?,Surface.Frame.Callables.projectsWindow,selected,plain,term_written,Surface.Frame.arithmeticInput]
  · intro at_ i
    rw [←authored,Forwarded.fold.eq_def]
    simp only [authored]
    cases e <;> first | contradiction | simp [extendPath,receiver?,Surface.Frame.Callables.projectsWindow,selected,plain]
termination_by e

theorem field_term (hit : PlacePath.parse (.field e tag) = some path) :
    term (.field e tag) = selection (.field e tag) (term e) none := by
  rw [PlacePath.parse_field] at hit
  obtain ⟨_,seen,_⟩ := Option.map_eq_some'.mp hit
  exact (plain_selections seen).1 tag

theorem index_term (hit : PlacePath.parse e = some path) :
    term (.index e at_ i) = selection (.index e at_ i) (term e) (some (term i).toInput) :=
  (plain_selections hit).2 at_ i

theorem index_coordinates (hit : PlacePath.parse e opened = some path) :
    (term (.index e at_ i)).coordinates = (term e).coordinates.push (term i).toInput := by
  rw [←authored,Forwarded.fold.eq_def]
  cases e <;> first | contradiction | rw [(extendPath_inputs _).2.1]; rfl

private theorem path_inputs (hit : PlacePath.parse e opened = some path) :
    (term e).coordinates.toList = path.coordinates.map (fun x => (term x).toInput) := by
  cases e with
  | name n => cases hit; rw [←authored,Forwarded.fold.eq_def]; rfl
  | field e k =>
    rw [PlacePath.parse_field] at hit
    obtain ⟨p,seen,rfl⟩ := Option.map_eq_some'.mp hit
    rw [PlacePath.project_indices,←authored,Forwarded.fold.eq_def]
    simp only [fieldStep,fieldSteps_eq,(extendPath_inputs _).2.1]
    exact path_inputs seen
  | index e s i =>
    obtain ⟨p,seen,rfl⟩ := Option.map_eq_some'.mp hit
    rw [index_coordinates seen]
    simp [PlacePath.coordinates,path_inputs seen]
  | window =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hit
    rw [←authored,Forwarded.fold.eq_def,(extendPath_inputs _).2.1]
    rfl
  | _ => cases hit
termination_by e

/-- Nested reads and writes take their coordinates in the original
    lexical order, before deciding which required a saved value. -/
theorem path_coordinates (hit : PlacePath.parse e opened = some path) :
    (term e).coordinates.toList.map Input.term = path.coordinates := by
  rw [path_inputs hit, List.map_map]
  simp [Function.comp_def,term_written]

/-- An edit uses the word reader for every authored coordinate, in
    order and with the original expression sites. -/
theorem edit_coordinates {t : Token} (hit : PlacePath.parse e opened = some path) (mark : t.text = "edit") :
    (term (.unary t e)).indexReads.toList = path.coordinates.map (fun i => (term i).toInput.coordinateInput) := by
  rw [←authored,Forwarded.fold.eq_def]
  simp only [authored]
  dsimp only [markedTerm]
  rw [(extendPath_inputs _).2.2]
  simp [unaryTerm,mark,path_inputs hit,Function.comp_def]

def replaceCell? (site : Surface.Site) (origin : WrittenStore) (block? : Option (String → Read Unit))
    (opened : Option String := none) : Read Bool := do
  let target := origin.target
  match parsed : PlacePath.parse target opened with
  | some (.index base site_ x fields) =>
    let path := PlacePath.index base site_ x fields
    let some p ← path.resolve | return false
    let source := ResidentSource.mk origin path (by simp [path,PlacePath.coordinates]) ⟨opened,parsed⟩
    let store := Indexed.Inputs.mk source (term origin.value).toInput (term_written origin.value)
      (term target).coordinates.toList (path_coordinates parsed)
    replaceCell Context.indexEffects @value site p store block?
    return true
  | _ => return false

theorem branch_recorded (e : Expr) (route : Route)
    (ok : ((branch e route).run ctx).run initial_ = .ok (value_,done)) :
    ∃ site ∈ done.program.conditions.toList, site.term = e ∧ (site.yes,site.no) = successors route := by
  obtain ⟨⟨atoms,st⟩,_,written⟩ := Core.Result.bind_ok ok
  let r := successors route
  let site : Condition.Site := ⟨(term e).term,atoms,r.1,r.2⟩
  have pushed : done.program.conditions = st.program.conditions.push site :=
    congrArg (fun p => p.2.program.conditions) (Except.ok.inj written).symm
  exact ⟨site,by simp [pushed],term_written e,rfl⟩

end Vive.Compiler.Correspondence.Framed
