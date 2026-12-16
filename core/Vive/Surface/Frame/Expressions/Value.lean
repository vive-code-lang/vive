-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.ChoiceLenders
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.Frame.Expressions.FloatConstant
import Vive.Surface.Frame.Expressions.Selection

/-! Lower a framed value into an optional typed destination. -/

namespace Vive.Surface.Frame.Expressions

/-- Copy in source order and retain the written prefix on refusal. For
    static bytes, a full destination window admits packed constant stores.
    The short path shares the dynamic copy loop. -/
private def writeBytes (t : Token) (dst at_ src : String) (dest : Option String) : Compile String := do
  let s := t.toSite
  let out ← resultPlace dest
  let slow ← freshLabel
  let done_ ← freshLabel
  let length ← freshWord
  emit s ["bytes.len",length,dst]
  emit s ["le",at_,length,"?"]
  let count ← if Core.ByteLiterals.quoted src then do
    let data ← liftM <| Core.ByteLiterals.decode src
    let window ← freshSlot "mutbytes"
    emit s ["bytes.window",window,dst,at_,toString data.size,"else",slow]
    let mut i := 0
    while i < data.size do
      let (width,layout) := if data.size-i ≥ 8 then (8,"u64le")
        else if data.size-i ≥ 4 then (4,"u32le") else if data.size-i ≥ 2 then (2,"u16le") else (1,"u8")
      let mut value := 0
      for j in [:width] do value := value + data[i+j]!.toNat * 256^j
      emit s ["bytes.write",window,toString i,layout,toString value,"?"]
      i := i+width
    emit s ["drop",window]
    emit s ["add",out,at_,toString data.size]
    jump s done_
    mark s slow
    pure (toString data.size)
    else do
      let len ← freshWord
      emit s ["bytes.len",len,src]
      pure len
  let head ← freshLabel
  let finish ← freshLabel
  let i ← freshWord
  let pos ← freshWord
  let byte ← freshWord
  emit s ["set",i,"0"]
  mark s head
  emit s ["lt",i,count,"else",finish]
  emit s ["add",pos,at_,i]
  emit s ["bytes.load",byte,src,i,"?"]
  emit s ["bytes.store",dst,pos,byte,"?"]
  emit s ["add",i,i,"1"]
  jump s head
  mark s finish
  emit s ["add",out,at_,count]
  mark s done_
  return out

/-- Resolve names against the lexical types without loading or capturing the place. -/
private def fieldSpelling (site : Token) (arg : Expr) : Compile String := do
  let .field _ last := arg | problem site "nameof expects a declared record field"
  let some (root,fields) := placePath arg | problem site "nameof expects a named record place"
  let s ← get
  let some ty := s.types[(s.binding? root.text).getD root.text]? | problem root "unknown record place"
  if let .error why := s.shapes.project ty fields then problem last why
  return last.text

private def Evaluator.unary (eval : Evaluator) (op : Token) (arg : Expr)
    (dest expected : Option String) : Compile String := do
  if op.text == ".." then
    let some ty := (← dest.mapM placeType).join <|> expected | problem op "..0 needs a destination type"
    let ctx ← get
    let layout ← match ctx.calls.zeroLayout ctx.shapes ty with
      | .ok x => pure x
      | .error why => problem op s!"cannot fill '{ty}' with ..0: {why}"
    return ← zeroField arg.site layout dest
  if op.text == "move" then
    let (instruction,src,ty) ← transfer op arg
    let dst ← if let some dst := dest then pure dst else freshSlot ty
    emit op.toSite [instruction,src,dst]
    return dst
  if op.text == "&" then return ← eval.borrow op arg dest
  if op.text == "-" then
    if let .literal _ n := arg then
      match (← get).shapes.negativeType? n ((← dest.mapM placeType).join <|> expected) with
      | .error why => syntaxP <| parseError op "S_TYPE" why
      | .ok none => pure ()
      | .ok (some ty) =>
        let dst ← if let some dst := dest then pure dst else freshSlot ty
        return ← assignSlot op.toSite (some dst) ("-" ++ toString n)
  if op.text == "~" then
    let x ← if ← (operandContext (← get)).untypedInteger arg then eval.intOperand arg arg dest else eval.numberInput arg false
    let context := (← dest.mapM placeType).join <|> expected
    let ty := ((← placeType x) <|> context).getD "word"
    let shapes := (← get).shapes
    let ty := if booleanSyntax arg then "bool" else ty
    let mask ← if shapes.scalar? ty matches some (.var _) then do
        let ones ← freshSlot ty
        emit op.toSite ["int.wrap_sub",ones,"0","1"]
        pure ones
      else do
        let some d := shapes.integerDomain? ty | problem op "bitwise complement requires an integer"
        pure (if d.rep.signed then "-1" else toString d.rep.upper)
    return ← arithmetic {op with text := "^"} x mask dest expected (shapes.isWord ty)
  match op.text with
  | "@" => problem op "expected a scalar packed layout for a byte address"
  | "-" =>
    let x ← eval.intOperand arg arg dest
    if let some ty ← floatType? x then return ← floatResult op.toSite ty dest "fp.neg" [x]
    return ← arithmetic op "0" x dest expected
  | _ => problem op "unknown unary word operator"

private def Evaluator.selectNumber (eval : Evaluator) (t : Token) (a b : Expr)
    (dest expected ready : Option String) : Compile String := do
  let s ← get
  let readyType ← ready.mapM fun x => do return (x, (← placeType x).getD "word")
  let inputs := fun ty (input : Expr → Compile String) => do
    let some (x, source) := readyType | eval.operands #[a,b] fun _ e => input e
    let x ← match s.shapes.integerFit (some source) (some ty) with
      | .wider d => promoteInteger a.site x ty d
      | _ => pure x
    Observe.group do return #[← hold a (x,false), ← hold b (← input b,false)]
  let target := (← dest.mapM placeType).join <|> expected
  if let some ty ← (operandContext s).selection? a b (numberType a) (numberType b) target readyType then
    let pick := fun x y out => do
      let (op,l,r) ← predicateOperands (.binary t a b) ⟨.lt,t.text == "min",false⟩ x y
      choose t.toSite (fun yes no => emit t.toSite [op,l,r,"->",yes,no])
        (assignSlot t.toSite (some out) y) (assignSlot t.toSite (some out) x)
    if (s.shapes.floatName? ty).isSome then
      let inputs ← inputs ty fun arg => eval.input arg (some ty) (some ty)
      if s.ambientArithmetic then return ← ambient t.toSite ty (t.text ++ "_first") inputs.toList ty dest
      return ← scalarResult t.toSite ty dest expected (pick inputs[0]! inputs[1]!)
    return ← scalarResult t.toSite ty dest expected fun out => do
      let (x,y) ← eval.pair a b (some out) (ready := ready)
      let x ← if immediateNumber a && immediateNumber b then assignSlot a.site (some (← freshSlot ty)) x else pure x
      let (y,x) ← s.shapes.integerOperands y x (← placeType y) (← placeType x) (promoteInteger t.toSite)
      pick x y out
  if let some ty := (← dest.mapM integerType?).join then
    problem t s!"{t.text} operand does not fit {ty}"
  let #[x,y] ← inputs "word" eval.wordInput | problem t "min and max take two words"
  let r ← resultPlace dest
  let (yes,no) := if t.text == "min" then (x,y) else (y,x)
  emit t.toSite ["select.lt",r,x,y,yes,no]
  return r

private def booleanXor (op : Token) (lhs rhs : Expr) (dest : Option String)
    (numericPeer : Option Expr := none) : Compile Bool := do
  if op.text != "^" then return false
  (← get).shapes.booleanXor (← dest.mapM placeType).join id numberType lhs rhs numericPeer

private def Evaluator.binary (eval : Evaluator) (op : Token) (lhs rhs : Expr)
    (dest expected : Option String) : Compile String := do
  if rhs matches .binary .. then
    let receiver := (← dest.mapM placeType).join <|> expected
    if let some (last,ops) := (operandContext (← get)).scalarTail? lhs rhs receiver Expr.name Expr.literal then
      -- Each left operand is read before the suffix emits any commands.
      let start := (← get).lines.size
      let issue := fun t x y dst ty => do
        let st ← get
        if st.observed.isSome && start < st.lines.size then
          if let .name n := x then
            let place ← resolveOperand n
            let held : ScalarRead := {place,saved := place,start,stop := st.lines.size}
            modify fun s => {s with observed := s.observed.map fun o => {o with reads := o.reads.push held}}
        step t x y (.number dst ty) none
      let y ← ops.foldlM (fun y (t,x) => do
        let slot ← issue t x y none none
        return Expr.name (t.toSite.token slot)) last
      return ← issue op lhs y dest expected
  if ← booleanXor op lhs rhs dest then
    scalarResult op.toSite "bool" dest expected fun out =>
      discard <| walk false none [] op lhs rhs (.xor out)
  else
    let contextual ← openPrecision lhs (operandContext <$> get)
    walk contextual none [] op lhs rhs (.number dest expected)
where
  step (op : Token) (lhs rhs : Expr) (target : InfixReceiver) (left : Option String) : Compile String := do
    match target with
    | .xor out =>
      let input := fun e => eval.input e (some "bool") (some "bool")
      let (x,y) ← Observe.group do
        let slot ← match left with | some x => pure (x,false) | none => inputSlot (input lhs)
        let x ← holdBefore lhs slot rhs
        return (x,← input rhs)
      emit op.toSite ["bool-xor",out,x,y]
      return out
    | .number dest expected =>
      if extremum op.text then return ← eval.selectNumber op lhs rhs dest expected left
      let kind := IntegerOp.parse? op.text
      let shifted := kind.any IntegerOp.shifts
      let (x,y) ← eval.pair lhs rhs dest (shifted := shifted) (ready := left)
      let (y,x) ← if kind.isSome && !shifted then
          (← get).shapes.integerOperands y x (← placeType y) (← placeType x) (promoteInteger op.toSite)
        else pure (y,x)
      arithmetic op x y dest expected

  -- Select the left operand's width before descending. A completed
  -- arithmetic result occupies its own slot before the right operand runs.
  walk (contextual : Bool) (width : Option Expr) (rest : List (String → Compile String)) (op : Token) (lhs rhs : Expr)
      (target : InfixReceiver) : Compile String :=
    let start := do rest.foldlM (fun x advance => advance x) (← step op lhs rhs target none)
    match lhs with
    | .binary child a b =>
      let next := fun x => step op lhs rhs target (some x)
      match target with
      | .xor _ =>
        if child.text != "^" then start else do
          walk false none (next::rest) child a b (.xor (← freshSlot "bool"))
      | .number dest expected => do
        let peer := if op.text == "^" then some rhs else none
        if !arithmeticOperator child.text || (← booleanXor child a b none peer) then start
        else if !contextual then walk false none (next::rest) child a b (.number none none)
        else
          let (ty,width) ← (operandContext (← get)).infixReceiver width op lhs rhs
            (numberType lhs) (numberType rhs) (Option.join <$> dest.mapM placeType) expected
          walk true width (next::rest) child a b (.number (← ty.mapM freshSlot) none)
    | _ => start

private def Evaluator.directChoice (eval : Evaluator) (test yes no : Expr) (out : String) : Compile Bool := do
  let arm := fun
    | Expr.literal _ n => pure (if n <= wordMax then some (toString n) else none)
    | e => do
      let s ← get
      let owns := fun n => s.types[n]?.bind s.calls.storageType? matches some (.named ..)
      let some t := s.logical.choicePlace? s.path owns s.newlyDeclared out e | return (wordConstant? e).map toString
      unless (← operandType t).any s.shapes.isWord do return none
      return some (← resolveOperand t)
  let (some a, some b) := (← arm yes, ← arm no) | return false
  discard (eval.selectWord test (some out) a b)
  return true

private def Evaluator.callValue (eval : Evaluator) (e : Expr) (t : Token) (args : Array Expr)
    (dest expected : Option String) (checked : Bool) : Compile String := do
  let context := (← dest.mapM placeType).join <|> expected
  let contextual : Compile (Option String) := do
    if let some x ← eval.contextual? t args context dest checked then return x
    if t.intrinsic "static" then
      let #[expr] := args | problem t "static expects one floating expression"
      return ← floatConstant t expr dest
    if t.text == "if word" then
      let #[test,yes,no] := args | problem t "expected two conditional values"
      let shapes := (← get).shapes
      let direct := eval.directChoice test yes no
      if let some out := dest then
        if context.any shapes.isWord then
          if ← direct out then return out
      let receive := fun (arg : Expr) (out : String) => do
        -- Open a selected typed view straight into its raw reborrow.
        -- The cut still uses its own units and the reserved lender slot.
        if arg matches .field .. then
          let calls := (← get).calls
          if (← placeType out).bind calls.storageType? == some .bytes then
            if let some (_, .view false .octet) ← calls.byteReceiver? declaredByteType? e then
              if let some (base,ty) ← byteProjection? arg then
                return ← eval.openByteView arg base ty (some out)
        eval.value arg (some out)
      let select := fun result => do
        if dest != some result && (← placeType result).any shapes.isWord then
          if ← direct result then return
        choose t.toSite (eval.branch test) (receive yes result) (receive no result)
      if context.any shapes.isInteger && !contextualInteger e then
        if let some ty ← (operandContext (← get)).selection? yes no (numberType yes) (numberType no) context then
          return ← scalarResult t.toSite ty dest expected select
      if let some ty := choiceHome? shapes (← get).calls context dest e then
        let home ← freshSlot ty
        select home
        return ← lendTemporary t.toSite ty home dest
      let result ← if let some slot := dest then pure slot
        else if expected.any shapes.isScalar then freshSlot (← numberType e)
        else freshSlot (← initialType (← bindingType e) e)
      let kind ← if dest.isSome then pure context else placeType result
      let calls := (← get).calls
      if let some ty := kind.filter calls.selectsLender then
        let st ← get
        let prior := st.choiceLenders?
        let lits ← calls.literalLenders st.path ty e (LocalCall.lender? st.localCalls) producerInputs?
        for lit in lits do
          let slot ← assignSlot t.toSite (some (← freshSlot "bytes")) lit
          modify fun s => {s with bindings := s.bindings.insert lit slot}
        let picked ← if lits.isEmpty then pure result else freshSlot (← initialType ty e)
        let resolve := fun arm => do
          let some c ← expressionCall? arm | return none
          return some (c.callee,(← c.operands).toList)
        let parent := fun ty => do
          let slot ← freshSlot ty
          let name := ((← get).slotLabels.lookup result).getD result
          let name := if privateName name then "selected reference" else name
          modify fun st => {st with slotLabels := (slot,name) :: st.slotLabels}
          return slot
        let hints := operandHints (← get) (bindingHint true)
        if let some p ← hints.choiceLenders? prior e picked ty resolve parent then
          let arm := fun (arg : Expr) => do
            let some arm := p.arms.lookup arg.site | receive arg picked
            unless arm.aliases.isEmpty do
              modify fun st => {st with types := st.types.insertMany arm.aliases}
            discard <| receive arg arm.target
            for (src,dst) in arm.relays do emit arg.site ["borrow.place",dst,src]
            return result
          modify fun st => {st with choiceLenders? := some p}
          choose t.toSite (eval.branch test) (arm yes) (arm no)
          modify fun st => {st with choiceLenders? := prior}
          unless lits.isEmpty do
            modify fun s => {s with bindings := lits.foldl (·.erase ·) s.bindings}
            return ← assignSlot t.toSite (some result) picked
          return result
      select result
      return result
    if let some root ← (← get).calls.byteWriter? t probe placeType then
      let #[offset,source] := args | problem t "write expects an offset and a byte view"
      let (pos,src) ← eval.pair offset source
      return ← writeBytes t root pos src dest
    if let some (ty,repr) := (← get).shapes.bitConstructor? t then
      let #[arg] := args | problem t "from_bits expects one word"
      let x ← if ← isFloatType ty then eval.wordInput arg else eval.numberInput arg
      return ← fromRawBits t.toSite ty repr x dest expected
    return none
  if let some x ← contextual then return x
  let t := targetToken t (← callAt t)
  let intrinsic : Compile (Option String) := do
    if t.isIntrinsic then
      if args.isEmpty then
        let name := Source.Targets.name t.text
        if let some query := Source.LayoutQuery.fromCall? name then
          let (_, [ty]) ← liftM (Core.nameArg t.text)
            | problem t s!"{name} expects one type argument"
          let out ← resultPlace dest
          emit t.toSite [query.op,out,ty]
          return out
      if let some op := t.floatIntrinsic? then
        unless args.size == op.arity do problem t s!"wrong operand count for {t.text} (expected {op.arity}, got {args.size})"
        let shapes := (← get).shapes
        let context := (← dest.mapM floatType?).join <|> expected.filter (fun ty => (shapes.floatName? ty).isSome)
        let ty ← context.elim (floatInputType (bindingHint true) args) pure
        let inputs ← eval.operands args fun _ arg => eval.input arg (some ty) (some ty)
        return ← floatArithmetic t.toSite ty t.text inputs.toList dest
      if t.text == "maskof" then return ← eval.value (← codeMask t args) dest expected
      if t.text == "nameof" then
        if args.size == 1 then return ← literalName t.toSite (← fieldSpelling t args[0]!) dest
        if args.size == 2 then
          let some book := catalogName? args[0]! | problem t "nameof expects a code family and its numeric value"
          return ← codeSpelling t book (← eval.wordInput args[1]!) dest
        problem t "nameof expects a field or a code family and its numeric value"
      if let some read := ResidentRead.ofName? t.text then
        let (src,ty) ← residentSource read t args
        let inputs ← eval.operands (args.extract 1 args.size)
        let fetch := fun out => emit t.toSite <|
          if read matches .loan then [t.text,out,src,"?"] else t.text :: src :: (inputs.toList ++ [out,"?"])
        let st ← get
        if !st.shapes.isScalar ty then
          let out ← dest.elim (freshSlot ty) pure
          fetch out
          return out
        -- Preserve an earlier scalar until the destructive read succeeds.
        let vacant := Callables.freshResults dest.toList [] st.newlyDeclared
        return ← scalarResult t.toSite ty dest expected fun out => do
          if dest != some out || (st.singleVisit && vacant.get out) then
            beginResult t.toSite out ty
            fetch out
          else
            let tmp ← resultSlot t.toSite ty
            fetch tmp
            discard <| assignSlot t.toSite (some out) tmp
      if let some ty := (← get).calls.allocationResult? t expected then
        let op := Source.Targets.name t.text
        if op != "owner.from" && args.size != 1 then problem t s!"{op} expects one word count"
        let inputs ← eval.operands args
        let out ← match dest with | some d => pure d | none => freshSlot ty
        if op != t.text && dest.isSome then
          let actual ← placeType out
          unless actual.any ((← get).calls.inlineResult ty) do
            problem t s!"{t.text} requires a {ty} destination"
        emit t.toSite (op :: out :: (inputs.toList ++ ["?"]))
        return out
      if t.wordBuiltin then
        if extremum t.text then problem t "min and max require at least two operands"
        let args ← eval.operands args
        let r ← resultPlace dest
        emit t.toSite (t.text :: r :: args.toList)
        return r
    if let some ty ← numericConstructor? t then
      let #[a] := args | problem t "numeric conversion expects one argument"
      let shapes := (← get).shapes
      let kind := shapes.scalar? ty
      if kind == some .word then
        if let some dst := dest then
          if let some target := (← placeType dst).filter shapes.narrowsWord then
            let arg := if let .name n := a then n.text else "value"
            conversionError t dst target s!"'{t.text}' returns an unsigned word" s!"{t.text}({arg})"
      if let some precision := kind.bind shapes.floatSpelling? then
        return ← scalarResult t.toSite ty dest expected fun dst => do
          if ← (operandContext (← get)).untypedFloat a then discard <| eval.value a (some dst)
          else discard <| toFloat t.toSite precision (← eval.numberInput a) (some dst)
      return ← eval.convertInteger t.toSite a ty dest expected true
    return none
  if let some x ← intrinsic then return x
  if let some result ← eval.callResult? t args context dest checked (some t.text) then return result
  requireVisibleCall t
  let env ← get
  -- Failed alias binding leaves valid constructors out of the layout index.
  if let some scope := env.calls.aliasScope then
    if let .error why := scope.get then throw why
  let reason := match Core.nameArg t.text with
    | .error why => why
    | .ok (name,_) =>
      let scope := if (env.calls.scopeAt? t.toSite).isSome then " in the template's defining scope" else ""
      let hasTag := fun (shape : RecordShape) => (shape.case? name).isSome
      let types := (env.calls.nominalsAt t.toSite).bindings
      let known := env.shapes.direct.values.any hasTag ||
        types.values.any (fun ty => (env.shapes.lookup? ty).any hasTag)
      let hint := if known then
          s!". Qualify the case with its variant type, or annotate the destination and write '.{spellName name}(...)'" else ""
      s!"unknown procedure '{name}'{scope}{hint}"
  syntaxP <| Surface.parseError t "S_NAME" reason

def Evaluator.lowerValue (eval : Evaluator) (e : Expr) (dest : Option String := none)
    (expected : Option String := none) (checked := false) : Compile String := do
  -- Ordinary calls need no place selection. Loans and membership tests
  -- still go through the receiver and predicate rules below.
  let call := if let .propagate _ arg := e then arg else e
  if let .call t args := call then
    if !scalarPlaceRead call && !predicateSyntax call then
      return ← eval.callValue call t args dest expected (checked || e matches .propagate ..)
  let e ← eval.prepareSelection e
  if let some selected ← fixedPacket? e then return ← eval.value selected dest expected checked
  if let some (site,payload,start,count) ← bitField? bindingType e then
    let op := bitOperation site
    let full := count matches .literal _ 64
    let dst := if full then dest else none
    let selected ← match start with
      | none => eval.value payload dst
      | some first => do
        let (x,y) ← Observe.group do
          let x ← holdBefore payload (← inputSlot (eval.word payload)) first
          return (x,← eval.numberInput first)
        arithmetic (site.token ">>") x y dst
    if full then return selected
    let mask ← match count with
      | .literal _ width => pure (toString (2 ^ width - 1 : Nat))
      | _ => do
        let offset ← op "-%" "64" (← eval.wordInput count) none
        op ">>%" (toString wordMax) offset none
    return ← op "&" selected mask dest
  if let some (base,ty) ← byteProjection? e then
    return ← eval.readByteView e base ty dest expected
  if booleanSyntax e then return ← eval.booleanValue e dest expected
  if let some t := decimalAtom? e then
    let ty := ((← dest.mapM placeType).join <|> expected).bind (← get).shapes.floatName?
    if t.isDecimal || ty.isSome then
      let out ← dest.elim (freshSlot (ty.getD "f64")) pure
      return ← floatConstant t e (some out)
  -- A scalar receiver can read a loan or widen an integer. Typed
  -- operations publish through scalarResult.
  if (dest.isSome || expected.isSome) && scalarPlaceRead e then
    let target := (← dest.mapM placeType).join <|> expected
    if let some ty := target then
      let shapes := (← get).shapes
      if (shapes.scalar? ty).isSome then
        let from_ ← match e with
          | .name n => do
            let ty ← operandType n
            if ty.isNone && validName n.text then
              syntaxP <| Surface.parseError n "S_NAME" s!"unknown place '{n.text}'"
            pure (ty.getD "")
          | _ => bindingType e
        let r := shapes.integerRead (← get).calls.storageType? (some from_) (some ty)
        if r.implicit then
          let out ← match dest with | some out => pure out | none => freshSlot ty
          let src ← match e with
            | .unary {text := "&", ..} (.name n) => resolveOperand n
            | _ => eval.value e
          readInteger e.site out src r
          return out
        if let (.name t, some out, .checked) := (e,dest,r.fit) then
          if r.referent?.isSome || shapes.isInteger from_ || shapes.boolean from_ then
            let src := (← get).calls.nominals.visible from_
            conversionError t out ty s!"'{t.text}' has type {src}" t.text
  if e matches .field .. | .index .. then
    if let some path ← hostPath? e then
      let out ← readHost eval.coordinateInput path dest
      if dest == some out then return out
      return ← assignSlot e.site dest out
  match e with
  | .awaitTask op arg =>
    let (ticket, result) ← awaitResult op arg
    emit op.toSite ["unpack",ticket]
    let some dst := dest | return result
    if (← get).isScalar ((← placeType result).get!) then
      return ← eval.value (.name (op.toSite.token result)) dest expected
    publishResult op.toSite dst result
    return dst
  | .propagate _ arg => eval.value arg dest expected true
  | .window parent site first count | .unary { text := "edit", .. } (.window parent site first count) =>
    eval.readWindow e parent site first count dest expected
  | .literal t n =>
    if n > wordMax then problem t "integer does not fit in a word"
    assignSlot t.toSite dest (toString n)
  | .name t => assignSlot t.toSite dest (← resolveOperand t)
  | .unary op arg => eval.unary op arg dest expected
  | .binary op lhs rhs => eval.binary op lhs rhs dest expected
  | .field base field =>
    if let .typeQuery ty := field.role then
      let out ← resultPlace dest
      emit field.toSite [field.text,out,ty]
      return out
    if let .endpoint ty := field.role then
      return ← scalarResult field.toSite ty dest expected fun out => do
        if field.text == "inf" || field.text == "nan" then
          let some ps := (← get).shapes.floatPrecisions? ty | problem field "expected a floating type"
          let bits := ps.map fun p => toString (specialBits p (field.text == "nan"))
          emit field.toSite ("fp.from_bits" :: out :: bits)
        else
          let some (.var p) := (← get).shapes.scalar? ty | problem field "expected an integer parameter"
          emit field.toSite ["int.set",out,p ++ "." ++ field.text]
    eval.readField e base field dest expected
  | .index base s idx => eval.readIndex e base s idx dest
  | .call t args => eval.callValue e t args dest expected checked
  | _ => problem (e.site.token "") "expected a word expression or an explicit place operation"

end Vive.Surface.Frame.Expressions
