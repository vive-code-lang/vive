-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  if op.text == "&" then
    if let some path ← borrowedPath? op arg then
      let (p,_) ← residentPlace arg path eval.coordinateInput dest
      if p.fields.isEmpty then return p.root
      return ← p.borrow op dest
    return ← (← resolvePlace op arg).borrow op dest
  if op.text == "-" then
    if let .literal _ n := arg then
      if (← dest.mapM integerType?).join.isSome then return ← assignSlot op.toSite dest ("-" ++ toString n)
      if n != 0 && dest.isNone && expected.isNone && (← get).logical.isSome then
        return ← assignSlot op.toSite (some (← freshSlot "i64")) ("-" ++ toString n)
  if op.text == "~" then
    let x ← if contextualInteger arg then eval.intOperand arg arg dest else eval.value arg
    let context := (← dest.mapM placeType).join <|> expected
    let ty := ((← placeType x) <|> context).getD "word"
    let shapes := (← get).shapes
    let some d := shapes.integerDomain? (if arg matches .boolean .. then "bool" else ty)
      | problem op "bitwise complement requires an integer"
    let mask := if d.rep.signed then "-1" else toString d.rep.upper
    return ← arithmetic {op with text := "^"} x mask dest expected (shapes.isWord ty)
  let x ← if op.text == "!" then eval.conditionInput arg
    else if op.text == "-" then eval.intOperand arg arg dest else eval.word arg
  match op.text with
  | "@" => problem op "expected a scalar packed layout for a byte address"
  | "!" =>
    let r ← resultPlace dest
    Observe.choice "==" x "0" r 1 0
    emit op.toSite ["select.eq",r,x,"0","1","0"]
    return r
  | "-" =>
    if let some ty ← floatType? x then return ← floatResult op.toSite ty dest "fp.neg" [x]
    return ← arithmetic op "0" x dest expected
  | _ => problem op "unknown unary word operator"

private def Evaluator.binary (eval : Evaluator) (e : Expr) (op : Token) (lhs rhs : Expr)
    (dest expected : Option String) : Compile String := do
  if op.text == "&&" || op.text == "||" then return ← eval.materialize e dest
  if op.text == "^" && ((← isBoolean dest) || (dest.isNone && (← bindingType e) == "bool")) then
    let out ← dest.elim (freshSlot "bool") pure
    let (x,y) ← Observe.group do
      let x ← holdBefore lhs (← eval.input lhs (some "bool")) rhs
      return (x,← eval.input rhs (some "bool"))
    emit op.toSite ["bool-xor",out,x,y]
    return out
  let mixed := commonArithmetic op.text
  let (x,y) ← eval.pair lhs rhs dest (comparison? op.text).isSome mixed (IntegerOp.shift? op.text).isSome
  let (y,x) ← if mixed then
      (← get).shapes.integerOperands y x (← placeType y) (← placeType x) (promoteInteger op.toSite)
    else pure (y,x)
  arithmetic op x y dest expected

private def Evaluator.callValue (eval : Evaluator) (e : Expr) (t : Token) (args : Array Expr)
    (dest expected : Option String) (checked : Bool) : Compile String := do
  if ← staticFloat t then
    let #[expr] := args | problem t "static expects one floating expression"
    return ← floatConstant t expr dest
  if t.text == "if word" then
    let #[test,yes,no] := args | problem t "expected two conditional values"
    let context := (← dest.mapM placeType).join <|> expected
    let shapes := (← get).shapes
    let select := fun result => choose t.toSite (eval.branch test) (eval.value yes (some result)) (eval.value no (some result))
    if context.any shapes.isInteger && !contextualInteger e then
      if let some ty := shapes.selectionType? false yes no (← bindingHint true yes) (← bindingHint true no) then
        return ← scalarResult t.toSite ty dest expected select
    let result ← if let some slot := dest then pure slot
      else freshSlot ((← get).initialType (← bindingType e) e)
    if let (.literal _ first, .literal _ second) := (yes, no) then
      if (← placeType result).any (← get).shapes.isWord then
        let truth := fun _ => do
          let x ← eval.conditionInput test
          Observe.choice "!=" x "0" result first second
          pure ("eq",x,"0",true)
        let (op,left,right,reversed) ← match test with
          | .binary comparison a b => do
            if let some cmp := comparison? comparison.text then
              let (x,y) ← eval.pair a b none true
              let (op,left,right) ← predicateOperands t.toSite cmp x y
              Observe.choice comparison.text x y result first second
              pure (op,left,right,cmp.reversed)
            else truth ()
          | _ => truth ()
        let a ← eval.word yes
        let b ← eval.word no
        selectValue t.toSite op result left right (if reversed then b else a) (if reversed then a else b)
        return result
    select result
    return result
  if membership t.text then
    return ← eval.materialize e dest
  if (← get).logical.isSome then
    if let [receiver,method] := t.text.splitOn "." then
      let root ← resolve receiver
      if let some ty ← placeType root then
        if (← get).calls.writesBytes ty method then
          let #[offset,source] := args | problem t "write expects an offset and a byte view"
          let (pos,src) ← eval.pair offset source
          return ← writeBytes t root pos src dest
  if let some (ty,repr) ← bitsConstructor? t.text then
    let #[arg] := args | problem t "from_bits expects one word"
    let x ← if repr matches .fp .. then eval.wordInput arg else eval.word arg
    return ← fromRawBits t.toSite ty repr x dest expected
  let t := {t with text := ← callTarget t.text}
  if args.isEmpty then
    let name := Source.Targets.name t.text
    if let some query := Source.LayoutQuery.fromCall? name then
      if ← intrinsicAvailable name then
        let (_, [ty]) ← liftM (Core.nameArg t.text)
          | problem t s!"{name} expects one type argument"
        let out ← resultPlace dest
        emit t.toSite [query.op,out,ty]
        return out
  if let some op ← floatIntrinsic? t.text then
    unless args.size == op.arity do problem t s!"wrong operand count for {t.text} (expected {op.arity}, got {args.size})"
    let context := (← dest.mapM floatType?).join <|> (← expected.mapM floatName?).join
    let ty ← context.elim (floatInputType (bindingHint true) args) pure
    let inputs ← eval.operands args fun arg => eval.input arg (some ty) (some ty)
    return ← floatArithmetic t.toSite ty t.text inputs.toList dest
  if ← intrinsicReflection t then
    if t.text == "maskof" then return ← eval.value (← codeMask t args) dest expected
    if args.size == 1 then return ← literalName t.toSite (← fieldSpelling t args[0]!) dest
    if args.size == 2 then
      let .name book := args[0]! | problem t "nameof expects a code family and its numeric value"
      return ← codeSpelling t book (← eval.wordInput args[1]!) dest
    problem t "nameof expects a field or a code family and its numeric value"
  if (← get).logical.isSome && Callables.wordBuiltin t.text && !(← hasCall t.text) then
    if extremum t.text then
      let args := extremumOperands t args
      let #[a,b] := args | problem t "min and max require at least two operands"
      let s ← get
      let target := (← dest.mapM placeType).join <|> expected
      if let some ty := s.shapes.selectionType? s.ambientArithmetic a b (← bindingHint true a) (← bindingHint true b) target then
        if (s.shapes.floatName? ty).isSome then
          let (x,y) ← eval.pair a b dest
          let p := (← floatType? x).getD ty
          return ← ambient t.toSite p (t.text ++ "_first") [x,y] p dest
        return ← scalarResult t.toSite ty dest expected fun out => do
          let (x,y) ← eval.pair a b (some out)
          let x ← if integerAtom a && integerAtom b then assignSlot a.site (some (← freshSlot ty)) x else pure x
          let (y,x) ← s.shapes.integerOperands y x (← placeType y) (← placeType x) (promoteInteger t.toSite)
          let p ← integerPredicate t.toSite "lt" x y
          let (u,v) := if t.text == "min" then (x,y) else (y,x)
          choose t.toSite (fun yes no => emit t.toSite ["eq",p,"1","->",yes,no])
            (assignSlot t.toSite (some out) u) (assignSlot t.toSite (some out) v)
      if let some ty := (← dest.mapM integerType?).join then
        problem t s!"{t.text} operand does not fit {ty}"
      let #[x,y] ← eval.operands args | problem t "min and max take two words"
      let r ← resultPlace dest
      let (yes,no) := if t.text == "min" then (x,y) else (y,x)
      emit t.toSite ["select.lt",r,x,y,yes,no]
      return r
    let args ← eval.operands args
    let r ← resultPlace dest
    emit t.toSite (t.text :: r :: args.toList)
    return r
  if let some ty ← numericConstructor? t.text then
    let #[a] := args | problem t "numeric conversion expects one argument"
    if ty != "word" then
      return ← scalarResult t.toSite ty dest expected fun dst => do
        if ty == "f32" || ty == "f64" then
          if (decimalAtom? a).isSome then discard <| eval.value a (some dst)
          else discard <| toFloat t.toSite ty (← eval.word a) (some dst)
        else if contextualInteger a then
          discard <| eval.value a (some dst)
        else if (← eval.typedPredicate? a (some dst) none).isNone then
          castInto t.toSite dst (← eval.word a)
    let s ← get
    if let some dst := dest then
      if let some ty := (← placeType dst).filter s.shapes.narrowsWord then
        let arg := if let .name n := a then n.text else "value"
        conversionError t dst ty s!"'{t.text}' returns an unsigned word" s!"{t.text}({arg})?"
    if integerAtom a || a matches .boolean .. then
      return ← eval.word a (some (← resultPlace dest)) (some "word")
    let call ← expressionCall? a
    let convert ← if call.isSome then pure false
      else pure (s.shapes.convertsToWord s.calls.storageType? (← bindingType a))
    if call.isNone && !convert && !(a matches .binary ..) then return ← eval.word a dest
    -- Reserve a known conversion result before lowering its operand.
    -- For a call, specialization decides whether a conversion is needed.
    let target ← if convert then pure (some (← resultPlace dest)) else pure dest
    let x ← if let some c := call then do
      let #[x] ← eval.callResults c (dest.map fun dst => #[Destination.word dst])
        | problem t "Word expects one call result"
      pure x
    else eval.word a
    if target == some x then return x
    if convert || (← placeType x).any (s.shapes.convertsToWord s.calls.storageType?) then
      let dst ← resultPlace target
      castInto t.toSite dst x
      return dst
    return ← assignSlot t.toSite target x
  if let some result ← eval.application? e expected dest checked then return result
  requireVisibleCall {t with text := ← callTarget t.text}
  let call := {target := t, args, callee := Callable.valueFrame args.size}
  let results ← eval.callResults call (dest.map fun n => #[Destination.place n])
  return results[0]!

def Evaluator.lowerValue (eval : Evaluator) (e : Expr) (dest : Option String := none)
    (expected : Option String := none) (checked := false) : Compile String := do
  let e ← eval.prepareSelection e
  if let some selected ← fixedPacket? e then return ← eval.value selected dest expected checked
  if let some (site,payload,start,width) ← bitField? bindingType e then
    let op := bitOperation site
    let dst := if width == 64 then dest else none
    let selected ← match start with
      | none => eval.value payload dst
      | some first => do
        let (x,y) ← Observe.group do
          let x ← holdBefore payload (← eval.word payload) first
          return (x,← eval.wordInput first)
        op ">>" x y dst
    if width == 64 then return selected
    return ← op "&" selected (toString (2 ^ width - 1 : Nat)) dest
  if let some (base,ty) ← byteProjection? e then
    return ← eval.readByteView e base ty dest expected
  if let some dst ← eval.typedPredicate? e dest expected then return dst
  if let some t := decimalAtom? e then
    let ty := ((← dest.mapM placeType).join <|> expected).bind (← get).shapes.floatName?
    if t.isDecimal || ty.isSome then
      let out ← dest.elim (freshSlot (ty.getD "f64")) pure
      return ← floatConstant t e (some out)
  -- An integer receiver can read a loan or widen a value. Typed
  -- operations publish through scalarResult.
  if (dest.isSome || expected.isSome) && (e matches .name .. | .field .. | .index ..) then
    let target := (← dest.mapM placeType).join <|> expected
    if let some ty := target then
      let shapes := (← get).shapes
      if shapes.isInteger ty then
        let from_ ← match e with
          | .name n => pure ((← nameType n.text).getD "")
          | _ => bindingType e
        let r := shapes.integerRead (← get).calls.storageType? (some from_) (some ty)
        if r.implicit then
          let out ← match dest with | some out => pure out | none => freshSlot ty
          readInteger e.site out (← eval.word e) r
          return out
        if let (.name t, some out, .checked) := (e,dest,r.fit) then
          if r.referent?.isSome || shapes.isInteger from_ then
            conversionError t out ty s!"'{t.text}' has type {from_}" t.text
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
  | .matchValue t .. => problem t "scalar match values require ordinary Source expressions"
  | .propagate _ arg => eval.value arg dest expected true
  | .window parent site first count | .unary { text := "edit", .. } (.window parent site first count) =>
    eval.readWindow e parent site first count dest expected
  | .literal t n =>
    if n > wordMax then problem t "integer does not fit in a word"
    assignSlot t.toSite dest (toString n)
  | .boolean s b => assignBoolean s dest b
  | .name t => assignSlot t.toSite dest (← resolve t.text)
  | .unary op arg => eval.unary op arg dest expected
  | .binary op lhs rhs => eval.binary e op lhs rhs dest expected
  | .field base field =>
    if let .endpoint ty := field.role then
      return ← scalarResult field.toSite ty dest expected fun out =>
        emit field.toSite ["int.set",out,ty ++ "." ++ field.text]
    eval.readField e base field dest
  | .index base s idx => eval.readIndex e base s idx dest
  | .call t args => eval.callValue e t args dest expected checked
  | _ => problem (e.site.token "") "expected a word expression or an explicit place operation"

end Vive.Surface.Frame.Expressions
