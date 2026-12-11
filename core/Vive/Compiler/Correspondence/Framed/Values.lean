-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallResults
import Vive.Compiler.Correspondence.Framed.Copies
import Vive.Compiler.Correspondence.Framed.Constructors
import Vive.Compiler.Correspondence.Framed.Membership
import Vive.Surface.Frame.CallRole

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site Comparison)
open Surface.Frame (clipped)

private def intrinsic (ctx : Context) (n : String) :=
  ctx.source.body.logical.isSome && !(ctx.calls.contains n) &&
    (["min", "max", "clz", "ctz", "sext", "sar", "mulhi"].contains n || (Core.IR.LaneOp.parse? n).isSome)

private def floatInputType (args : List Input) : Read String := do
  for arg in args do
    unless contextualFloat (← read) arg.term do
      if let some ty ← floatName? (← arg.typeHint true) then return ty
  return "f64"

private def extremumType? (target : String) (args : List Input) : Read (Option String) := do
  unless Surface.Frame.extremum target do return none
  let [a,b] := args | return none
  let shapes := (← read).source.environment.shapes
  return shapes.selectionType? (← get).scope.ambient a.term b.term (← a.typeHint true) (← b.typeHint true)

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
          if let some slot ← path.acquire then return ← (path.select slot).borrow t.term.site out
        t.borrow t.term.site out
      else t.eval out}
  else t.toInput

private def calculateTerms (t : Token) (lhs rhs : Term) (dst : Option String) (test := false)
    (expected : Option String := none) : Read String := do
  let (x, y) ← lhs.toInput.pair rhs.toInput dst (Surface.comparison? t.text).isSome (Surface.Frame.commonArithmetic t.text)
  calculate t x y dst test expected

/-- The mask names select codes, independently of any live places. Read
    each tagged condition with the ordinary literal selection and word OR. -/
private def flagMask (t : Token) (terms : List Term) (dst : Option String) : Read String := do
  let book :: members := terms | throw "missing mask family"
  let some name := book.term.bareName? | throw "expected a mask family"
  let some group := (← read).source.environment.codes.group? name.text | throw "unknown mask family"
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
      tests := tests.push (scalar choice (conditional key.toSite test yes.toInput no.toInput))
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

private def complement (e : Expr) (t : Token) (input : Term) : Term :=
  let value := contextualScalar e fun expected dst => do
    let a ← input.eval none
    let ty := (← typeOf a).getD (if input.term matches .boolean .. then "bool" else "word")
    let shapes := (← read).source.environment.shapes
    let some d := shapes.integerDomain? ty | throw "expected an integer"
    let ones := toString (d.rep.decode (UInt64.ofNat (UInt64.size - 1)))
    let xor := {t with text := "^"}
    if shapes.isWord ty then arithmetic xor a ones dst
    else calculate xor a ones dst (expected := expected)
  {value with hint? := some fun _ => input.toInput.typeHint true}

private def unaryTerm (e : Expr) (t : Token) (arg : Expr) (input : Term) : Term :=
  if t.text == Surface.Frame.Logical.Updates.checkedField then
    scalar e fun dst => do
      let some field := dst | throw "checked update needs a field"
      input.toInput.payload field true
  else if t.text == "edit" then
    let v := scalar e fun dst => do
      if let some (src,ty) ← byteProjection? arg then
        let ty := Core.Ty.bytesOf true ty.packedFormat?
        if src matches .window .. then return ← projectWindow t.toSite (input.element?.getD input.toInput) ty dst
        return ← wholeBytes t.toSite src ty dst
      let some w := input.window? | throw "an edit binding requires a window"
      w.open arg.site true dst
    {v with window? := input.window?, sequence? := some (sequencePlace arg input.coordinates),
            indexReads := input.coordinates.map Input.coordinateInput}
  else if e.windowEnd?.isSome then scalar e fun _ => input.toInput.coordinateInput
  else if t.text == ".." then contextualScalar e fun expected dst => do
    let .literal site 0 := input.term | return ← input.eval dst
    let some ty := (← dst.mapM typeOf).join <|> expected | throw "..0 needs a destination type"
    let ctx ← read
    let shape ← liftM (ctx.calls.zeroLayout ctx.source.environment.shapes ty)
    zero site.toSite shape dst
  else if t.text == "!" then negation e input
  else if t.text == "~" then complement e t input
  else contextualScalar e fun expected dst => do
    match t.text with
    | "&" => input.borrow t.toSite dst
    | "move" => move t.toSite input.term dst
    | "-" =>
      if let some n := Surface.Frame.decimalAtom? e then
        let ty := (← dst.mapM floatPlace?).join
        if n.isDecimal || ty == some "f32" || ty == some "f64" then return ← decimal n.toSite e dst
      if let some n := Surface.Frame.negatedInteger? e then
        let number := "-" ++ toString n
        if (← fixedDestination? dst).isSome then return ← put t.toSite dst number
        if n != 0 && dst.isNone && expected.isNone && (← read).source.body.logical.isSome then
          return ← put t.toSite (some (← temporary "i64")) number
      let v ← if contextualFloat (← read) input.term then input.toInput.number input.toInput dst else input.toInput.word
      minus t v dst expected
    | other => throw s!"unsupported unary operator '{other}'"

/-- An indexed receiver already occupies the first operand. Use the
    same marked input and coordinate reader as a written loan. -/
def Callee.writtenInputs (c : Callee) (terms : List Term) : Read (List Input) := do
  if !c.indexedMode.isEmpty then
    let first :: rest := terms | throw "missing indexed receiver"
    let site := first.term.site.token c.indexedMode
    let input := unaryTerm (.unary site first.term) site first.term first
    return ← (input :: rest).mapM Term.callInput
  terms.mapM Term.callInput

private def floatConversion (site : Site) (ty : String) (arg : Input) (dst : Option String) : Read String := do
  if (Surface.Frame.decimalAtom? arg.term).isSome then return ← arg.readAs dst (some ty)
  let x ← arg.word
  let host := (← get).scope.ambient
  let source := (← typeOf x).getD "word"
  if let some source := (← read).source.environment.shapes.floatName? source then
    if source == ty then return ← put site dst x
    if host then return ← ambient site ty ("from_" ++ source) [x] ty dst
    let out ← result dst ty
    effect site "fp.convert" [out,x]
    return out
  let some domain := (← read).source.environment.shapes.integerDomain? source | throw "expected an integer"
  let n ← if source == "word" then pure x else do
    let n ← temporary
    effect site "int.bits" [n,x]
    pure n
  if host then return ← ambient site ty (Surface.Frame.floatIntegerLeaf domain.rep) [n] ty dst
  let out ← result dst ty
  if domain.lo >= 0 then
    effect site "fp.of_word" [out,n]
    return out
  -- The smaller of the two unsigned encodings is the magnitude,
  -- including at the negative endpoint. Restore the sign after rounding.
  let sign := 2 ^ (max 32 domain.rep.bits - 1)
  let mask := toString (2 * sign - 1)
  let raw ← temporary
  let magnitude ← temporary
  effect site "and" [raw,n,mask]
  effect site "sub" [magnitude,"0",raw]
  effect site "and" [magnitude,magnitude,mask]
  effect site "select.lt" [magnitude,raw,magnitude,raw,magnitude]
  effect site "fp.of_word" [out,magnitude]
  let done ← label
  effect site "le" [toString sign,raw] (.otherwise done)
  effect site "fp.neg" [out,out]
  mark site done
  return out

private def application (token : Token) (terms : List Term) (checked : Bool) (expected dst : Option String) : Read String := do
  let args := terms.map Term.toInput
  if let some out ← copyBytes? token args dst then return out
  let ctx ← read
  if staticFloat ctx token.text then
    let [arg] := args | throw "static expects one decimal expression"
    return ← decimal token.toSite arg.term dst
  let target := resolveTarget ctx token.text
  if args.isEmpty then
    let name := Source.Targets.name target
    if let some query := Source.LayoutQuery.fromCall? name then
      if reflectionAvailable ctx name then
        let (_, [ty]) ← liftM (Core.nameArg target) | throw "expected a type argument"
        let out ← result dst
        effect token.toSite query.op [out,ty]
        return out
  if let some op := floatIntrinsic? ctx target then
    unless args.length == op.arity do throw "incorrect floating operand count"
    let context := (← dst.mapM floatPlace?).join <|> (← expected.mapM floatName?).join
    let ty ← context.elim (floatInputType args) pure
    let inputs ← inputValues args fun arg => arg.pass ty (some ty)
    return ← floatArithmetic token.toSite ty target inputs dst
  if target == "maskof" && reflectionAvailable ctx target then return ← flagMask token terms dst
  if intrinsicName ctx target then
    match args with
    | [arg] => return ← fieldName token.toSite arg.term dst
    | [family,tag] =>
      let .name book := family.term | throw "expected a code family"
      return ← codeName token.toSite book.text (← tag.wordInput) dst
    | _ => throw "expected a field or a code family and its value"
  if let some (ty,kind) ← bitsConstructor? token.text then
    let [arg] := args | throw "expected one bit payload"
    let bits ← if kind matches .fp .. then arg.wordInput else arg.word
    return ← fromRawBits token.toSite ty kind bits dst expected
  if let some ty := ctx.numericConstructor? target then
    let [arg] := args | throw "expected one numeric conversion input"
    return ← receiveNumber token.toSite ty dst expected fun out => do
      if ty == "f32" || ty == "f64" then
        discard <| floatConversion token.toSite ty arg (some out)
      else if (arg.term matches .literal .. | .unary { text := "-", .. } (.literal ..)) ||
          (Surface.Frame.predicateSyntax arg.term && (ctx.source.environment.shapes.predicateForm? ty).isSome) then
        discard <| arg.eval (some out)
      else castInto token.toSite out (← arg.word)
  if Surface.Frame.wordConstructor target then
    let [arg] := args | throw "expected one word conversion input"
    if Surface.Frame.integerAtom arg.term then return ← arg.readAs dst (some "word")
    let called ← arg.produce?.elim (pure none) (·.word? dst)
    let convert ← if called.isSome then pure false
      else pure (ctx.source.environment.shapes.convertsToWord ctx.calls.storageType? (← arg.typeHint))
    if called.isNone && !convert && !(arg.term matches .binary ..) then
      let d ← arg.eval dst
      if dst.isSome then return d else return ← boolWord token.toSite d
    let dest ← if convert then pure (some (← result dst)) else pure dst
    let x ← called.elim arg.word pure
    if dest == some x then return x
    if convert || (← fixedDestination? (some x)).isSome then
      let d ← result dest
      castInto token.toSite d x
      return d
    return ← put token.toSite dest x
  if intrinsic ctx target then
    if let some ty ← extremumType? target args then
      let [a,b] := args | throw "expected two operands"
      if (ctx.source.environment.shapes.floatName? ty).isSome then
        let (x,y) ← a.pair b dst
        let p := (← floatPlace? x).getD ty
        return ← ambient token.toSite p (target ++ "_first") [x,y] p dst
      let s := token.toSite
      return ← receiveNumber s ty dst expected fun out => do
        let (x,y) ← a.pair b (some out) (compared := true)
        let (y,x) ← integerOperands s y x
        let (op,l,r) ← operands s ⟨.lt,false,false⟩ x y
        let (u,v) := if target == "min" then (x,y) else (y,x)
        let test := fun route => let (yes,no) := successors route; effect s op [l,r] (.branch yes no)
        alternatives s test (put s (some out) u) (put s (some out) v)
    if Surface.Frame.extremum target then
      let shapes := ctx.source.environment.shapes
      if let some ty := (← dst.mapM typeOf).join.filter shapes.fixedInteger then
        let [a,b] := args | throw "expected two operands"
        let (x,y) ← a.pair b
        let widen := fun (e : Input) (src : String) => do
          let from_ ← typeOf src
          unless shapes.extremumFits ty src from_ do throw "extremum operand outside the result domain"
          if !from_.any shapes.fixedInteger then return src
          let w ← temporary
          integerInto e.term.site (some .word) w src
          return w
        let word ← builtin token.toSite target [← widen a x, ← widen b y] none
        let out ← result dst ty
        castInto token.toSite out word
        return out
    return ← builtin token.toSite target (← inputValues args) dst
  let some callee ← callee? token (terms.head?.map (·.term)) | construct token.toSite target args expected dst checked
  match ← callee.apply (← callee.writtenInputs terms) (dst.map (fun n => [.place n])) expected with
  | [out] => return out
  | [] => return ""
  | _ => throw "expected one call result"

private def named (n : Token) : Term :=
  let e := Expr.name n
  scalar e fun dst => do
    if n.isDecimal then return ← decimal n.toSite e dst
    put n.toSite dst (← name n.text)

/-- Resolve the selectors of each cut against the preceding
    descriptor once, keeping the original sites and bound readers. -/
private def receiveWindow (root : Term) (edit : Bool) : Read Term := do
  let some cut := root.element? | return root
  let some w := cut.window? | return root
  unless clipped w.parent do return root
  let w ← w.cutSource edit
  let e := Expr.window w.parent cut.term.site w.start w.count
  let view := {scalar e (w.open e.site false) with window? := some w}
  return select view root.term
where
  select (view : Term) : Expr → Term
    | .field parent key =>
      let base := select view parent
      selection (.field base.term key) base none
    | _ => view

private def valuePlace (site : Site) (value : String) : Read String := do
  if value.startsWith "\"" then return ← put site (some (← temporary "bytes")) value
  return value

private def windowTerm (e base : Expr) (root : Term) (site : Site) (i n : Expr)
    (first count : Input) : Term :=
  let parent : Read SequencePlace := do
    if (← heldDescriptor? base).isSome then return ⟨← valuePlace base.site (← root.eval none),[]⟩
    if let some src ← sequencePlace base root.coordinates then return src
    let (place,keys) ← address base
    return ⟨".".intercalate (place::keys),[]⟩
  let acquire : Option Site → Read String := fun edit => do
    let value ← receiveWindow root edit.isSome
    let some at_ := edit | return ← valuePlace value.term.site (← value.eval none)
    let mark := at_.token "edit"
    (unaryTerm (.unary mark value.term) mark value.term value).eval none
  let window : WindowRead := ⟨base,parent,i,first.coordinateInput,n,count.coordinateInput,acquire,
    root.coordinates.map Input.coordinateInput⟩
  let resolve := bitSlice? root.toInput first n
  let selected := fun dst => do
    if let some bits ← resolve then return ← bits.eval dst
    window.open site false dst
  {scalar e selected with window? := some window, scalarWindow? := some resolve}

/-- A producer's declared result can supply type context before the
    ordered reader evaluates its operands. Derive generic evidence
    from the same written and inferred inputs as the call reader. -/
private def callHint (e : Expr) (t : Token) (args : List Input) (producing : Bool) : Read String := do
  let target := resolveTarget (← read) t.text
  if (floatIntrinsic? (← read) target).isSome then return ← floatInputType args
  if Surface.Frame.extremum target && intrinsic (← read) target then
    return (← extremumType? target args).getD "word"
  let fallback := do
    if t.text == "[]" then return ← arrayType args
    if let some (ty,.named record) ← constructorType? t.text none then
      if record.needsInference then return (← recordItems t.toSite args ty record).1
    typeFor e
  unless producing do return ← fallback
  let some callee ← callee? t (args.head?.map Input.term) | return ← fallback
  let mut c := callee.signature
  unless c.typeParams.isEmpty do
    let inputs := (← liftM (callee.arguments args)).actuals
    let mut evidence := #[]
    for (f,x) in c.inputs.zip inputs do
      evidence := evidence.push (f, ← x.typeHint true)
    let .ok resolved := (← read).calls.inferExpression c evidence none | return ← typeFor e
    c := resolved
  let [out] := c.successResults | return ← typeFor e
  return (out.type <|> c.frame.resultType out.name).getD "word"

private def selectionHint (e : Expr) (ty : String) : Read String := do
  let ctx ← read
  let shapes := ctx.source.environment.shapes
  match e with
  | .field _ key =>
    if (Surface.EncodingPart.ofName? key.text).isSome && (← encodingType? ty).isSome then return "word"
    if let some role := (ctx.calls.storageType? ty).bind (ctx.calls.byteSelection? · key.text) then
      if let some view := role.view? false then return view.spelling
      if let .member f := role then return (Surface.Frame.PackedLayout.ofFormat f.format).valueType
    if let .ok member := shapes.project ty [key.text] then return member
  | .index .. =>
    if let some fmt := (ctx.calls.storageType? ty).bind Core.Ty.packedFormat? then
      return (Surface.Frame.PackedLayout.ofFormat fmt).valueType
    if let some (_,elem) := shapes.indexed? ty then return elem
  | .window .. =>
    if let some (_,target) := ctx.calls.window? ty false then return target
  | .unary {text := "edit", ..} _ =>
    if let some (_,target) := ctx.calls.window? ty true then return target
  | .unary .. => return "ref<" ++ (ty.splitOn "@").head! ++ ">"
  | _ => pure ()
  return "word"

/-- A path reads its producer once at the operand position. Selectors
    rebuild the ordinary place reader on that result, including the
    written sites and the original index and bound readers. -/
private def extendPath (ordinary base : Term) (append : Term → Term) : Term :=
  if (PlacePath.parse base.term).isSome then ordinary else
  match base.path? with
  | none => ordinary
  | some p =>
    let numeric := match ordinary.term with
      | .field _ key => (Surface.EncodingPart.ofName? key.text).isSome && (invocation base.term).isSome
      | _ => false
    let parentType := base.toInput.typeHint true
    let acquire := do
      if numeric then
        if (← encodingType? (← parentType)).isSome then return none
      p.acquire
    let path := {p.map append with acquire,parentType}
    let input := path.map Term.toInput
    let eval := fun dst => do
      if let some slot ← acquire then return ← (input.select slot).eval dst
      ordinary.eval dst
    let read := scalar ordinary.term eval
    let hint := fun (_ : Bool) => do selectionHint ordinary.term (← parentType)
    {ordinary with hint? := some hint, eval, test := read.test, inspect := read.inspect,
                   resultPath? := some input, path? := some path}

private theorem extendPath_term (append : Term → Term) : (extendPath t b append).term = t.term := by
  unfold extendPath
  split <;> first | rfl | split <;> rfl

/-- Bind the first two operands to a binary reading before taking the next
    operand. Lookup still decides whether the name denotes a procedure. -/
private def operandTerms (t : Token) (args : List Term) : Read (List Term) := do
  let a :: b :: c :: rest := args | return args
  let ctx ← read
  let target := resolveTarget ctx t.text
  unless Surface.Frame.extremum target && intrinsic ctx target do return args
  let pair (lhs rhs : Term) :=
    let e := Expr.call t #[lhs.term,rhs.term]
    {contextualScalar e (application t [lhs,rhs] false) with
      hint? := some (callHint e t [lhs.toInput,rhs.toInput])}
  let (lhs,rhs) := (c::rest).foldl (fun (x,y) z => (pair x y,z)) (a,b)
  return [lhs,rhs]

private def invokeTerm (e : Expr) (t : Token) (args : List Term) (checked := false) : Term :=
  let inputs := args.map Term.toInput
  if let some (subject, members) := members? t.text inputs then
    decision e (members.decision e t.toSite subject)
  else if t.text == "if word" then
    let hint := do
      if let some ty ← heldDescriptor? e then return ty.spelling
      let [_,a,b] := inputs | throw "expected a ternary conditional"
      let shapes := (← read).source.environment.shapes
      return (shapes.selectionType? true a.term b.term (← a.typeHint true) (← b.typeHint true)).getD "word"
    let receive := fun (checked : Bool) (dst : Option String) => do
      let [test, yes, no] := args | throw "expected a ternary conditional"
      let out ← if let some slot := dst then pure slot else temporary (← initialType (← hint) e)
      conditional t.toSite test yes.toInput no.toInput (some out) checked
    let acquire := do
      let some ty ← heldDescriptor? e | return none
      let dst ← temporary (← initialType ty.spelling e)
      return some (← receive false (some dst))
    let path := ResultPath.mk acquire (fun slot => named (e.site.token slot)) hint
    {scalar e (receive false) with
      checked? := some (fun dst => receive true (some dst))
      hint? := some (fun _ => hint)
      path? := some path}
  else
    let invoke := fun (dst : Option Destination) => do
      let some callee ← callee? t (args.head?.map (·.term)) | return none
      let [out] ← callee.apply (← callee.writtenInputs args) (dst.map (fun d => [d])) | throw "expected one call result"
      return some out
    let receive := fun expected dst => do application t (← operandTerms t args) checked expected dst
    let acquire := do
      if let some out ← invoke (some .temporary) then return some out
      return some (← valuePlace e.site (← receive none none))
    let hint := fun producing => do callHint e t ((← operandTerms t args).map Term.toInput) producing
    let bind := fun slot => named (e.site.token slot)
    let path? := if !checked && (Surface.Frame.PackedLayout.access? e).isSome then none
      else some (ResultPath.mk acquire bind (hint true))
    {contextualScalar e receive (fun dst => invoke (dst.map .word)) with path?, hint? := some hint}

private def binary (e : Expr) (t : Token) (lhs rhs : Term) : Term :=
  if t.text == "&&" || t.text == "||" then shortCircuit e (t.text == "&&") lhs rhs
  else if let some cmp := Surface.comparison? t.text then
    compareTerms e t cmp (comparisonInput lhs) (comparisonInput rhs)
  else
    let value := contextualScalar e fun expected dst => do
      if t.text == "^" && (← dst.mapM boolPlace) == some true then
        let a ← holdBefore lhs.term (← lhs.eval none) rhs.term
        let b ← rhs.eval none
        consumes [a]
        effect t.toSite "bool-xor" [dst.get!, a.saved, b]
        return dst.get!
      calculateTerms t lhs rhs dst false expected
    let test := contextualScalar e fun expected dst => calculateTerms t lhs rhs dst true expected
    {value with inspect := test.inspect}

private def readPacked (site : Site) (path : Surface.Token) (args : List Input) (index : Input)
    (dst : Option String) : Read String := do
  let [order] := args | throw "expected one packed order"
  let (src,fmt) ← orderedField path
  packedRead site fmt.precision dst fun out =>
    withPackedSource src false fun base op => do
      let held ← holdBefore order.term (← order.wordInput) index.term
      let i ← index.coordinateInput
      consumes [held]
      packedOrder site fmt held.saved fun layout =>
        effect site op [out,base,i,layout] .propagate

/-- Fold the expression syntax to its value and conditional readings.
    Each binary decision selects which continuation can inspect the next
    term. Arithmetic and calls capture inputs in their written order. -/
def term (e : Expr) : Term :=
  match e with
  | .propagate _ arg@(.call t args) =>
    let x := invokeTerm arg t (args.map term).toList true
    {scalarInput {term := e, eval := x.eval, produce? := x.produce?} with hint? := x.hint?, path? := x.path?}
  | .propagate _ arg =>
    let x := term arg
    {scalarInput {term := e, eval := x.eval, produce? := x.produce?} with hint? := x.hint?, path? := x.path?}
  | .name n => named n
  | .literal t n => numeral t n
  | .boolean site b => scalar e fun dst => assignBool site dst b
  | .field arg key =>
    let parent := term arg
    extendPath (selection e parent none) parent fun value =>
      selection (.field value.term key) value none
  | .index arg@(.call t args) site i =>
    let terms := (args.map term).toList
    let pos := (term i).toInput
    let ordinary := scalar e (readPacked site t (terms.map Term.toInput) pos)
    extendPath ordinary (invokeTerm arg t terms) fun value =>
      selection (.index value.term site i) value (some pos)
  | .index arg site i =>
    let parent := term arg
    let pos := (term i).toInput
    extendPath (selection e parent (some pos)) parent fun value =>
      selection (.index value.term site i) value (some pos)
  | .window base site i n =>
    let parent := term base
    let first := (term i).toInput
    let count := (term n).toInput
    extendPath (windowTerm e base parent site i n first count) parent fun value =>
      windowTerm (.window value.term site i n) value.term value site i n first count
  | .unary t arg =>
    let parent := term arg
    let shared := if t.text == "&" then some parent.toInput else none
    let ordinary := {unaryTerm e t arg parent with borrowed? := shared}
    let base := if t.text == "&" || (t.text == "edit" && clipped arg) then parent else ordinary
    extendPath ordinary base fun value => unaryTerm (.unary t value.term) t value.term value
  | .binary t lhs rhs =>
    if t.text == ":" then {term rhs with term := e}
    else
      let a := term lhs
      let b := term rhs
      let hint := fun p =>
        let producing := p || Surface.Frame.commonArithmetic t.text
        binaryType t lhs rhs (a.toInput.typeHint producing) (b.toInput.typeHint producing)
      {binary e t a b with hint? := some hint}
  | .call t args => invokeTerm e t (args.map term).toList
  | _ => scalar e fun _ => throw s!"unsupported value at line {e.site.line}"
termination_by sizeOf e

def valueType (e : Expr) := (term e).toInput.typeHint

def value (e : Expr) (dst : Option String := none) := (term e).eval dst

/-- Evaluate the live inputs before allocating names for new result
    positions in an assignment or forwarded logical return. -/
def applied? (e : Expr) (dest : Option (List Destination)) (scalarPrefix := false)
    (statement := false) : Read (Option (List String)) := do
  let some (token, args) := invocation e | return none
  let some callee ← callee? token args[0]? | return none
  if scalarPrefix && callee.signature.successResults.length == 1 then return none
  let given ← callee.writtenInputs (args.toList.map term)
  let dest := if statement && Surface.Frame.forwardsTuple e then
    callee.signature.tupleNames?.map (fun ns => ns.map Destination.forwarded) else dest
  some <$> callee.apply given dest

def applyCall? (e : Expr) (dest : Option (List Destination)) : Read Bool := do
  return (← applied? e dest (statement := dest.isNone)).isSome

def resultOperand (e : Expr) : Read Expr := do
  unless e matches .field .. | .index .. | .window .. | .unary {text := "&", ..} _ |
      .unary {text := "edit", ..} _ do return e
  return (← (term e).toInput.prepared).term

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
  let held ← holdBefore index (← coordinateInput index) e
  let v ← fmt.elim (wordInput e) (floatPayload e)
  consumes [held]
  return (held.saved,v)

def branch (e : Expr) := (term e).branch

def literalGuard? (arg : Expr) (fail : String) (negated : Bool) : Read Bool := do
  let .call token args := arg | return false
  let inputs := args.toList.map fun e => (term e).toInput
  let some (subject, members) := members? token.text inputs | return false
  members.guard? arg token.toSite subject fail negated

private theorem unary_written : (unaryTerm e t arg input).term = e := by
  unfold unaryTerm
  repeat' first | rfl | split

theorem term_written (e : Expr) : (term e).term = e := by
  rw [term.eq_def]
  split <;> try rfl
  all_goals try rw [extendPath_term]
  all_goals try rfl
  all_goals try exact unary_written
  all_goals
    first | unfold binary | unfold invokeTerm
    dsimp only
    repeat' first | rfl | rw [extendPath_term] | split


private theorem PlacePath.project_indices (p : PlacePath) : (p.project f).coordinates = p.coordinates := by
  cases p <;> rfl

private theorem field_term (hit : PlacePath.parse (.field e tag) = some path) :
    term (.field e tag) = selection (.field e tag) (term e) none := by
  obtain ⟨p,seen,_⟩ := Option.map_eq_some'.mp hit
  rw [term.eq_def]
  simp [extendPath,term_written,seen]

private theorem index_term (hit : PlacePath.parse e = some path) :
    term (.index e at_ i) = selection (.index e at_ i) (term e) (some (term i).toInput) := by
  rw [term.eq_def]
  cases e <;> first | contradiction | simp [extendPath,term_written,hit]

private theorem index_coordinates (hit : PlacePath.parse e = some path) :
    (term (.index e at_ i)).coordinates = (term e).coordinates.push (term i).toInput := by
  rw [index_term hit]
  rfl

private theorem path_inputs (hit : PlacePath.parse e = some path) :
    (term e).coordinates.toList = path.coordinates.map (fun x => (term x).toInput) := by
  induction e using PlacePath.parse.induct generalizing path with
  | case1 n => cases hit; rw [term.eq_def]; rfl
  | case2 e k ih =>
    obtain ⟨p,seen,rfl⟩ := Option.map_eq_some'.mp hit
    rw [PlacePath.project_indices,term.eq_def]
    simp only [extendPath,term_written,seen,Option.isSome_some,↓reduceIte]
    exact ih seen
  | case3 e s i ih =>
    obtain ⟨p,seen,rfl⟩ := Option.map_eq_some'.mp hit
    rw [index_coordinates seen]
    simp [PlacePath.coordinates,ih seen]
  | case4 => simp [PlacePath.parse] at hit

/-- Nested reads and writes take their coordinates in the original
    lexical order, before deciding which required a saved value. -/
theorem path_coordinates (hit : PlacePath.parse e = some path) :
    (term e).coordinates.toList.map Input.term = path.coordinates := by
  rw [path_inputs hit, List.map_map]
  simp [Function.comp_def,term_written]

/-- An edit uses the word reader for every authored coordinate, in
    order and with the original expression sites. -/
theorem edit_coordinates {t : Token} (hit : PlacePath.parse e = some path) (mark : t.text = "edit") :
    (term (.unary t e)).indexReads.toList = path.coordinates.map (fun i => (term i).toInput.coordinateInput) := by
  rw [term.eq_def]
  by_cases cut : clipped e = true <;>
    simp [extendPath,scalar,scalarInput,unaryTerm,mark,cut,term_written,hit,Surface.Frame.Logical.Updates.checkedField,path_inputs hit,Function.comp_def]

def PlacePath.later (path : PlacePath) (edits : Expr → Bool) (x : Expr) :=
  (path.coordinates ++ [x]).tail.any edits

private theorem path_order {edits : Expr → Bool} (hit : PlacePath.parse e = some path) :
    snapshotNeeded edits (term e).coordinates = path.coordinates.tail.any edits := by
  unfold snapshotNeeded
  rw [←path_coordinates hit]
  cases (term e).coordinates.toList <;> simp [List.any_map,Function.comp_def]

/-- A direct typed index and a subscript whose inner computation may
    edit an enclosing element both record the original expression
    and result. The second form requests a snapshot of its parent. -/
theorem cell_recorded (parent : Expr) (i : Expr) (path : PlacePath) (parsed : PlacePath.parse parent = some path)
    (host : ((hostPath? (.index parent site i)).run ctx).run s = .ok (none,next))
    (typed : ((selected? (.index parent site i)).run ctx).run next = .ok (some p,begin_))
    (use : path.coordinates.isEmpty || path.later (ctx.editsStorage s (.index parent site i)) i)
    (ran : ((value (.index parent site i) target).run ctx).run s = .ok (dst,out)) :
    CapturedLookup (.index parent site i) (!path.coordinates.isEmpty) dst out := by
  have hit : PlacePath.parse (.index parent site i) = some (.index path site i []) := by simp [PlacePath.parse,parsed]
  obtain ⟨len,step,last,fields⟩ := selected_fields hit typed
  have simple : singleIndex p step = path.coordinates.isEmpty := by
    simp only [singleIndex,len,fields,List.reverse_nil,List.map_nil,List.isEmpty_nil,Bool.and_true]
    cases path.coordinates <;> simp
  have order : snapshotNeeded (ctx.editsStorage s (.index parent site i)) ((term parent).coordinates.push (term i).toInput) = path.later (ctx.editsStorage s (.index parent site i)) i := by
    rw [← index_coordinates parsed]
    exact path_order hit
  rw [←simple,←order] at use
  unfold value at ran
  rw [index_term parsed] at ran
  have taken := selection_recorded _ _ host typed last use ran
  simpa only [term_written,Expr.site,simple] using taken

theorem inner_snapshot (parent : Expr) (i : Expr) (path : PlacePath) (parsed : PlacePath.parse parent = some path)
    (indexed : path.coordinates ≠ []) (effectful : ctx.editsStorage s (.index parent site i) i)
    (host : ((hostPath? (.index parent site i)).run ctx).run s = .ok (none,next))
    (typed : ((selected? (.index parent site i)).run ctx).run next = .ok (some p,begin_))
    (ran : ((value (.index parent site i) target).run ctx).run s = .ok (dst,out)) :
    CapturedLookup (.index parent site i) true dst out := by
  have use : path.later (ctx.editsStorage s (.index parent site i)) i := by
    unfold PlacePath.later
    cases xs : path.coordinates with
    | nil => contradiction
    | cons => simp [effectful]
  have chosen := cell_recorded parent i path parsed host typed (by simp [use]) ran
  cases h : path.coordinates with
  | nil => contradiction
  | cons => simpa [h] using chosen

private theorem term_selection (hit : PlacePath.parse e = some (.index p site i fs)) :
    ∃ base pos, term e = selection e base pos := by
  cases e with
  | field _ _ => exact ⟨_,_,field_term hit⟩
  | index base _ _ =>
    obtain ⟨_,parsed,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,_,index_term parsed⟩
  | _ => simp [PlacePath.parse] at hit

/-- Inner subscripts that preserve the storage can follow a path of views or loans.
    Its names and subscripts belong to this exact expression. -/
theorem path_recorded (parsed : PlacePath.parse e = some (.index path site i fs))
    (host : ((hostPath? e).run ctx).run s = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,begin_))
    (nested : path.coordinates ≠ [] ∨ fs ≠ [])
    (quiet : path.later (ctx.editsStorage s e) i = false)
    (ran : ((value e target).run ctx).run s = .ok (dst,out)) : CapturedPath p.view e dst out := by
  obtain ⟨len,step,last,fields⟩ := selected_fields parsed typed
  have multiple : singleIndex p step = false := by
    simp only [singleIndex,len,fields]
    rcases nested with pars | tags
    · cases xs : path.coordinates <;> first | contradiction | simp
    · cases fs <;> first | contradiction | simp
  obtain ⟨base,pos,expr⟩ := term_selection parsed
  have staged := (path_order parsed).trans quiet
  unfold value at ran
  rw [expr] at ran staged
  exact selection_path base pos host typed last multiple staged ran

theorem view_recorded (parsed : PlacePath.parse e = some (.index path site i fs))
    (host : ((hostPath? e).run ctx).run s = .ok (none,next))
    (typed : ((selected? e).run ctx).run next = .ok (some p,begin_))
    (nested : path.coordinates ≠ [] ∨ fs ≠ [])
    (quiet : path.later (ctx.editsStorage s e) i = false)
    (view : p.steps[0]?.any (·.kind == "view"))
    (ran : ((value e target).run ctx).run s = .ok (dst,out)) : CapturedView e dst out := by
  simpa [Selected.view,view] using path_recorded parsed host typed nested quiet ran

/-- When an inner subscript can edit the receiver, the final field
    read is separately recorded on the resulting materialized row. -/
theorem field_recorded (parsed : PlacePath.parse (.field e tag) = some (.index path site i fs))
    (host : ((hostPath? (.field e tag)).run ctx).run s = .ok (none,next))
    (typed : ((selected? (.field e tag)).run ctx).run next = .ok (some p,begin_))
    (effectful : path.later (ctx.editsStorage s (.field e tag)) i)
    (ran : ((value (.field e tag) target).run ctx).run s = .ok (dst,out)) :
    CapturedField (.field e tag) dst out := by
  obtain ⟨_,step,last,fields⟩ := selected_fields parsed typed
  have some_ : fs ≠ [] := by
    obtain ⟨_,_,eq⟩ := Option.map_eq_some'.mp parsed
    rename_i p hit
    cases p <;> cases eq
    simp
  have multiple : singleIndex p step = false := by
    simp only [singleIndex,fields]
    cases fs <;> first | contradiction | simp
  have staged := (path_order parsed).trans effectful
  unfold value at ran
  rw [field_term parsed] at ran staged
  exact selection_field _ host typed last multiple staged ran

def replaceCell? (site : Surface.Site) (origin : WrittenStore) : Read Bool := do
  let target := requested origin.target
  match parsed : PlacePath.parse target with
  | some (.index base site_ x fields) =>
    let path := PlacePath.index base site_ x fields
    let some p ← path.resolve | return false
    let source := ResidentSource.mk origin path (by simp [path,PlacePath.coordinates]) parsed
    let store := Indexed.Inputs.mk source (term origin.value).toInput (term_written origin.value)
      (term target).coordinates.toList (path_coordinates parsed)
    replaceCell @value site p store
    return true
  | _ => return false

/-- The typed indexed assignment is recorded with the exact parser
    and source phrase that produced it. -/
theorem indexed_recorded {origin : WrittenStore} (parsed : PlacePath.parse (requested origin.target) = some (.index base at_ x fields))
    (selected : ((PlacePath.resolve (.index base at_ x fields)).run ctx).run before = .ok (some place,state))
    (wrote : ((replaceCell? site origin).run ctx).run before = .ok (ok,done)) :
    ok = true ∧ ∃ store ∈ done.program.stores.toList, store.toWrittenStore = origin := by
  unfold replaceCell? at wrote
  dsimp only at wrote
  split at wrote
  · rename_i b site_ c fs h
    simp only [parsed,Option.some.injEq,PlacePath.index.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    obtain ⟨⟨_,_⟩,hit,next⟩ := Core.Result.bind_ok wrote
    cases Except.ok.inj (selected.symm.trans hit)
    obtain ⟨⟨⟨⟩,t⟩,act,eq⟩ := Core.Result.bind_ok next
    cases eq
    obtain ⟨store,mem,original⟩ := replaceCell_recorded act
    exact ⟨rfl,store,mem,congrArg ResidentSource.toWrittenStore original⟩
  · rename_i excluded
    exact (excluded _ _ _ _ parsed).elim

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
