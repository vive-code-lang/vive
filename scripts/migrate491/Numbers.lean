-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Core.IR.TypeTraversal
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.Parser

/-! Observe casts and operand widths before draft 491 erases the source types. -/
namespace Vive.Surface.Frame.Numbers

private def preserve (site : Site) (ty : String) (reason := "value") : Compile Unit := do
  let c := (← get).cursor
  let span := c.expressionSpans[(site.line,site.column)]?
  let first := (span.map (·.1.toSite)).getD site
  let last := span.map fun (_,t) => (c.path,t.line,t.endColumn)
  let at_ := (c.path,first.line,first.column)
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "numbers",Lean.toJson at_,Lean.toJson (ty,reason,last,site.migrationRows)]).compress)

private def digit (site : Site) (bit : Bool) : Compile Unit :=
  preserve site (if bit then "1" else "0") "digit"

def wordSubtract (site : Site) (n : Nat) : Compile Unit :=
  preserve site (toString n) "subtract"

/-- A projection on a word immediate passed the number through. A typed
    receiver allocated a slot, even if its value was constant. -/
private def immediate? : Expr → Option Nat
  | .literal _ n => some n
  | .field (.boolean _ bit) {text := "bits", ..} => some (if bit then 1 else 0)
  | .field x {text := "bits", ..} => immediate? x
  | .window x@(.field _ {text := "bits", ..}) _ (.literal {text := "..", ..} 0) (.literal _ 64) =>
    immediate? x
  | .call {text := "word", ..} ⟨[x]⟩ => if x matches .literal .. then none else immediate? x
  | _ => none

/-- A shorter prefix masked the same immediate into a word slot. A single
    family can use both widths at one operand. -/
private def masked? : Expr → Option Nat
  | .window x@(.field _ {text := "bits", ..}) _ (.literal {text := "..", ..} 0) (.literal _ width) =>
    if width < 64 then (immediate? x).map (· % 2^width) else none
  | .field x {text := "bits", ..} | .call {text := "word", ..} ⟨[x]⟩ => masked? x
  | _ => none

/-- A predicate was encoded as a word. The same syntax input can also
    supply a typed integer or float whose representation must be retained. -/
def encodingInput (field : Token) (base : Expr) (ty : String) (predicate : Bool) : Compile Unit := do
  if predicate then preserve base.site "word" "bitInput"
  else preserve base.site ty "receiver"
  if field.text == "bits" && (immediate? (.field base field)).isNone then
    preserve field.toSite "word" (if predicate then "predicate" else "storedBits")

def rawWidth (e : Expr) (target : Option String) (subtract? : Option Site := none) : Compile Unit := do
  if let some n := masked? e then preserve e.site s!"word({n})" "masked"
  let shapes := (← get).shapes
  let literal := immediate? e
  -- An imported alias can mean a byte for one caller and a word for another.
  if literal.isSome && !(e matches .literal ..) then
    if let some peer := target.filter shapes.isWord then preserve e.site peer "materialized"
  -- Resolved endpoints became literals with no spelling. Their sign
  -- determined the default type when no fixed-width peer intervened.
  match e with
  | .literal {text := "", ..} n => preserve e.site (toString n) "naturalBound"
  | .unary {text := "-", ..} (.literal {text := "", ..} _) =>
    preserve e.site (if target.any shapes.isWord then "word" else "i64") "bound"
  | .unary {text := "-", ..} (.unary {text := "-", ..} (.literal {text := "", ..} n)) =>
    preserve e.site "i64" "bound"
    preserve e.site s!"(-{n})" "magnitude"
  | _ => pure ()
  let negated := negatedInteger? e
  if let some n := negated then
    let wrapping := (← get).logical.any (·.arithmetic.word == .wrapping)
    preserve e.site (toString n) (if wrapping then "wrappedMagnitude" else "magnitude")
  let some ty := target.filter shapes.fixedInteger | return
  let some d := shapes.integerDomain? ty | return
  if !d.unrestricted then
    let n? := literal.map Int.ofNat <|> negated.map fun n => -(Int.ofNat n)
    if let some n := n? then
      if n >= 0 || d.rep.signed then
        let offset := if subtract?.isSome then s!"(0 - {n})" else toString n
        let site := subtract?.getD e.site
        if !d.contains n then return ← preserve site offset "offset"
        preserve site offset "amount"
  if literal.isSome then
    preserve e.site ty (if e matches .literal .. then "literal" else "value")
  else if let some magnitude := negated then
    if magnitude == 0 || d.lo < 0 then preserve e.site ty "negated"
  else unless d.contains 0 && d.contains 1 do
    match e with
    | .boolean _ bit | .unary {text := "-", ..} (.boolean _ bit) => digit e.site bit
    | _ => pure ()

/-- A direct int.bits write kept the destination's low bits. -/
def representation (field : Token) (target : Option String) : Compile Unit := do
  if let some ty := target.filter (← get).shapes.fixedInteger then
    preserve field.toSite ty "representation"

/-- A word input evaluated a negative literal by subtracting from zero.
    A signed peer supplied the literal's type directly. -/
def negative (e : Expr) (peer? : Option String := none) : Compile Unit := do
  if negativeAtom e then
    if let some ty := peer? then
      preserve e.site ty "peer"
      rawWidth e peer?
    else preserve e.site "word"

def signedValue (e : Expr) (ty := "i64") : Compile Unit := do
  preserve e.site ty
  if negativeAtom e then rawWidth e (some ty)

def signedPair (a b : Expr) (ty := "i64") : Compile Unit := do
  signedValue a ty
  rawWidth b (some ty)

/-- A direct word destination also received the fresh slot on refusal. -/
def wordCall (t : Token) (a : Expr) (callee : Callable) (direct : Bool) : Compile Unit := do
  let [out] := callee.successResults | return
  if out.live || !callee.failureResults.any (·.name == out.name) then return
  let c := (← get).cursor
  let outer := c.expressionSpans[(t.line,t.column)]?
  let first := (outer.map Prod.fst).getD t
  let points : Option (Array (Nat × Nat)) := do
    let (_,last) ← outer
    let (start,stop) ← c.expressionSpans[(a.site.line,a.site.column)]?
    return #[(start.line,start.column),(stop.line,stop.endColumn),(last.line,last.endColumn)]
  let at_ := (c.path,first.line,first.column)
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "word_call",Lean.toJson at_,Lean.toJson (direct,c.path,points)]).compress)

/-- Equal numeric domains can still have different types (word and u64). -/
def promotion (site : Site) (source target : Option String) (branch := false) : Compile Unit := do
  let shapes := (← get).shapes
  let some a := source.bind shapes.integerDomain? | return
  let some ty := target | return
  let .wider b := shapes.integerFit source target | return
  let changed := a.rep.signed != b.rep.signed || a.rep.bits > b.rep.bits || a == b
  if changed || branch then preserve site ty (if changed then "value" else "choice")

private def contextualAt (s : State) (implicit : Bool) : Expr → Bool
  | .literal .. => true
  | .unary op x => (op.text == "~" || op.text == "-") && contextualAt s implicit x
  | .binary op x y =>
    contextualAt s implicit x && ((IntegerOp.shift? op.text).isSome || (commonArithmetic op.text && contextualAt s implicit y))
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => contextualAt s implicit a && contextualAt s implicit b
  | .call t args => Id.run do
    if !implicit && !extremum t.text then return false
    let .ok target _ := callTarget t.text s | return false
    if extremum target && !s.calls.contains target then
      return args.attach.all fun a => contextualAt s implicit a.val
    unless implicit do return false
    -- A receiver has already selected its worker. Keep the observed
    -- operand width when the written member has no explicit type arguments.
    let .ok (some c) := s.calls.lookup target |
      return (qualifiedMember? t.text).any fun (_,_,applied) => applied.isEmpty
    if c.typeParams.isEmpty then return false
    let [result] := c.successResults | return false
    let formal := fun (f : Source.Formal) => f.type.bind fun ty =>
      (s.calls.typeScope.resolve c.typeParams (unanchored ty)).toOption
    let some (.var p) := formal result | return false
    let slots := c.inputs
    if args.size != slots.length || args.any rangeArgument then return true
    for a in args.attach, f in slots do
      if formal f == some (.var p) && !contextualAt s implicit a.val then return false
    return true
  | .propagate _ e => contextualAt s implicit e
  | _ => false
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

private def contextual (s : State) := contextualAt s false

/-- A conversion consumes the completed arithmetic, including calls
    whose literal operands defaulted before the cast. -/
def intermediate (e : Expr) (value : String) (target : Option String) (conversion := false) : Compile Unit := do
  if integerAtom e || !contextualAt (← get) conversion e then return
  let some ty ← placeType value | return
  let shapes := (← get).shapes
  -- The shift observer has already fixed the data width. A conversion
  -- around the result belongs to the consuming operation.
  if let .binary op data _ := e then
    if (IntegerOp.shift? op.text).isSome && integerAtom data && shapes.fixedInteger ty then return
  if target.any (fun t => shapes.isInteger t conversion) && !(shapes.integerFit (some ty) target matches .identity) then
    preserve e.site ty (if conversion then "intermediate" else "value")

/-- A stored predicate widened unsigned arithmetic to word. An immediate
    could supply a numeric offset even outside the peer's refined domain. -/
private def booleanPeer (e : Expr) (peer : Option String) (boolean : Compile Bool)
    (arithmetic := false) (choice := false) : Compile Unit := do
  let shapes := (← get).shapes
  let some ty := peer.filter shapes.fixedInteger | return
  let some d := shapes.integerDomain? ty | return
  let fits := d.contains 0 && d.contains 1
  if let .boolean site bit := e then
    if fits then return ← preserve site ty "peer"
    if choice && !d.contains (if bit then 1 else 0) then return ← preserve site "word"
    return ← digit site bit
  if fits && (!arithmetic || d.rep.signed) then return
  if ← boolean then preserve e.site "word"

/-- A call lacking a fixed result width could default before being
    combined with a typed operand. Keep its completed specialization. -/
private def genericPeer (e : Expr) (ty? other? : Option String) : Compile Unit := do
  let ctx ← get
  let some source := ty?.bind ctx.shapes.scalar? | return
  let ty := source.spelling
  unless ty == "word" || ty == "i64" do return
  let some peer := other?.bind ctx.shapes.integerDomain? | return
  let .wider domain := ctx.shapes.integerFit other? (some ty) | return
  if peer == domain then return
  if contextualAt ctx true e && !contextual ctx e then preserve e.site ty

def operands (boolean : Expr → Compile Bool) (a b : Expr) (x y : String)
    (arithmetic := false) : Compile Unit := do
  let contextual := contextual (← get)
  let u ← placeType x
  let v ← placeType y
  genericPeer a u v
  genericPeer b v u
  let shapes := (← get).shapes
  if u.any shapes.isWord && v.any shapes.fixedInteger then preserve a.site "word" "materialized"
  if v.any shapes.isWord && u.any shapes.fixedInteger then preserve b.site "word" "materialized"
  -- A named nonnegative subject was read as a word when this instance's
  -- literal fit. Another instance can still need the original offset.
  if !arithmetic && (u == some "word" || v == some "word") then
    for (e,subject) in [(a,b),(b,a)] do
      if let .literal _ n := e then
        preserve e.site (toString n) "amount"
        if subject matches .name .. | .field .. | .index .. then preserve subject.site "word" "testSubject"
  -- An instance that needs no cast can still constrain another caller's promotion.
  for (e,ty,peer) in [(a,u,v),(b,v,u)] do
    if let some fixed := ty.filter shapes.fixedInteger then preserve e.site fixed "peerSlot"
    else if !arithmetic && integerAtom e && !peer.any shapes.fixedInteger then
      preserve e.site "word" "peerSlot"
  booleanPeer a v (boolean a) arithmetic
  booleanPeer b u (boolean b) arithmetic
  if x.toInt?.isSome then rawWidth a v
  if y.toInt?.isSome then rawWidth b u
  if !contextual b then intermediate a x v
  if !contextual a then intermediate b y u
  if (← get).shapes.integerFit u v matches .wider _ then promotion a.site u v
  else promotion b.site v u

/-- A negative bound could widen the subject to a signed type. -/
def interval (args : Array Expr) (types : Array String) (peer? : Option String) : Compile Unit := do
  if let some peer := peer? then
    for e in args, ty in types do promotion e.site (some ty) (some peer)
    return
  let contextual := contextual (← get)
  if types.any (← get).shapes.fixedInteger then
    for e in args do
      if !integerAtom e && contextual e then preserve e.site "word"

/-- Constrain the shift itself. Its immediate need not inhabit the count's refinement. -/
def shift (op : Token) (a : Expr) (value count : String) : Compile Unit := do
  unless (IntegerOp.shift? op.text).isSome do return
  let raw := a matches .field _ {text := "bits", ..} | .window (.field _ {text := "bits", ..}) ..
  let left ← placeType value
  if (masked? a).isSome || (raw && (immediate? a).isNone) then preserve op.toSite "word" "shiftSlot"
  else if let some ty := left then preserve op.toSite ty "shiftSlot"
  let ty := (← placeType count).getD "word"
  unless (← get).shapes.fixedInteger ty do
    if integerAtom a || (immediate? a).isSome then preserve op.toSite "word" "shiftSlot"
    return
  if let .boolean site bit := a then digit site bit
  else unless integerAtom a || (immediate? a).isSome do return
  preserve op.toSite ty "shift"

/-- Unsigned choices used the receiving type, or word for an intermediate. -/
def selection (boolean : Expr → Compile Bool) (site : Site) (a b : Expr) (x y : String) (target : Option String)
    (direct := false) : Compile Unit := do
  let ctx ← get
  let value := fun ty => (ctx.shapes.integerRead ctx.calls.storageType? (some ty) target).referent?.getD ty
  let x := value x
  let y := value y
  booleanPeer a (some y) (boolean a) (choice := true)
  booleanPeer b (some x) (boolean b) (choice := true)
  rawWidth a target
  rawWidth b target
  let contextual := contextual ctx
  let s := ctx.shapes
  -- A signed instance needed no arm conversion, even when another
  -- instance of the same family evaluated the choice in a word.
  if s.isInteger x && s.isInteger y then
    let ty := (target.filter s.fixedInteger <|> s.selectionType? false a b x y).getD "word"
    if target.isNone || target.any s.isWord then
      genericPeer a (some ty) (some y)
      genericPeer b (some ty) (some x)
    for e in [a,b] do preserve e.site ty "arm"
  if signedLiterals a b then
    unless direct do signedPair a b
  else if negativeAtom a || negativeAtom b then
    let peer? := (if direct then target.filter s.canBeNegative else none) <|> s.selectionType? false a b x y
    negative a peer?
    negative b peer?
  if !(s.isInteger x && s.isInteger y) || s.canBeNegative x || s.canBeNegative y then return
  let ty := target.getD "word"
  if s.fixedInteger ty && ((!contextual a && s.isWord x) || (!contextual b && s.isWord y)) then
    return ← promotion site (some "word") target
  if !s.isInteger ty || (!contextual a && x == ty) || (!contextual b && y == ty) then return
  if !contextual a && s.fixedInteger x then preserve a.site ty
  else if !contextual b && s.fixedInteger y then preserve b.site ty

/-- Draft destinations could fix a generic input or convert a chosen field.
    An unchanged input still supplies a width if another expansion needs a cast. -/
def typedOperand (e : Expr) (ty target : String) : Compile Unit := do
  let ctx ← get
  let r := ctx.shapes.integerRead ctx.calls.storageType? (some ty) (some target)
  if !contextual ctx e && (ctx.shapes.isInteger ty || r.referent?.isSome) && !(r.fit matches .identity) then
    preserve e.site target
  else preserve e.site target "peerSlot"

/-- A generic call could allocate a fixed integer slot for a choice
    before reading either arm. Keep the type arguments of that slot. -/
def callOperand (e : Expr) (ty target : String) : Compile Unit := do
  let ctx ← get
  if ty != target && target.back == '>' && (e matches .call {text := "if word", ..} _) &&
      ctx.shapes.fixedInteger target && !contextual ctx e then
    preserve e.site target
  else typedOperand e ty target

/-- A declared field could determine the type of the entire initializer.
    Keep any resulting narrowing and the draft's former promotions. -/
def inferredField (hint : Expr → Compile String) (e : Expr) (target : String) : Compile Unit := do
  let ctx ← get
  unless ctx.shapes.isInteger target && !contextual ctx e do return
  let .ok ty _ := hint e ctx | return
  if ctx.shapes.integerFit (some ty) (some target) matches .checked then
    typedOperand e ty target
  else promotion e.site (some ty) (some target)

private def specialization (t : Token) (args : List String) (pin : Bool) (producer := false) : Compile Unit := do
  let site := Lean.Json.mkObj [("argument", Lean.toJson ((← get).cursor.path,t.line,t.column))]
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "type_arguments",site,Lean.toJson (args,pin,producer,t.migrationRows)]).compress)
  pure ()

/-- Preserve the source name even if a nested binding uses a fresh physical slot. -/
def typePlace (place : Token) : Compile Unit := do
  let state ← get
  let some ty := state.types[state.path place.text]? | return
  let site := Lean.toJson (state.cursor.path,place.line,place.column)
  let role := Lean.toJson (place.text,ty,place.migrationRows)
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "type_place",site,role]).compress)
  pure ()

/-- Keep alternatives that need no type arguments when a static row
    selects an ordinary constructor or indexed editor at the same site. -/
def applicationTarget (t : Token) (name : String) : Compile Unit := do
  let at_ := Lean.toJson (t.line,t.column,name,t.migrationRows)
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "application_target",.str (← get).cursor.path,at_]).compress)
  pure ()

/-- Check nested tags against the selected field type. Repeating an
    operand hint here would infer each nested record twice. -/
private def needsReceiver (shapes : RecordShapes) (ty : Core.Ty) : Expr → Bool
  | .propagate _ e | .index e _ _ => needsReceiver shapes ty e
  | .call t args =>
    let empty := if args.isEmpty then qualifiedMember? t.text else none
    let declares := fun n =>
      let tag := match empty with
        | some (owner,tag,"") => if n == owner then tag else t.text
        | _ => t.text
      ((shapes.lookup? n).bind (·.case? tag)).isSome
    t.text == "if word" || t.text == "." || ty.foldNamed (fun found n _ => found || declares n) false ||
      args.attach.any fun a => needsReceiver shapes ty a.val
  | _ => false
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

/-- Draft 491 could infer a key from a peer before considering the
    operands of a contextual record, bare tag or aggregate choice. -/
private def aggregate (ty : Core.Ty) : Bool :=
  ty matches .named _ (_ :: _) | .array ..

private def qualifiedCase (s : State) (owner label : String) : Bool :=
  match qualifiedMember? label with
  | some (scope,tag,"") => s.calls.nominals.resolve scope == owner &&
      ((s.shapes.lookup? owner).bind (·.case? tag)).isSome
  | _ => false

private def typedPeer? (s : State) (ty : Core.Ty) : Expr → Option (Token × List String)
  | .propagate _ e => typedPeer? s ty e
  | .call t xs => do
    if t.text == "[]" then
      let .array _ elem := ty | none
      return ← xs.attach.findSome? fun a => typedPeer? s elem a.val
    let name := s.calls.nominals.resolve t.text
    if let .named owner args := ty then
      if !args.isEmpty && (name == owner || xs.isEmpty && qualifiedCase s owner t.text) then
        return (t,args.map Core.Ty.spelling)
    -- An alias can reorder parameters. A generic producer can return the whole row.
    let scope := s.calls.typeScope
    let (params,formal) ← scope.alias? name <|> do
      let .ok target _ := callTarget t.text s | none
      let .ok (some c) := s.calls.lookup target | none
      let [out] := c.successResults | none
      return (c.typeParams,← (scope.resolve c.typeParams (← out.type)).toOption)
    guard (!params.isEmpty)
    let bindings ← formal.receiverBindings? ty
    return (t,← params.mapM fun p => (bindings.lookup p).map Core.Ty.spelling)
  | _ => none
decreasing_by
  all_goals first | decreasing_tactic | have := Array.sizeOf_lt_of_mem a.property; simp_wf; omega

/-- A caller can select the complete input type of a nested expression.
    Read it after argument inference, including defaults shared by named peers. -/
def pinCall (s : State) (c resolved : Callable) (xs : Array Expr) : Bool := Id.run do
  let inputs := c.inputs
  for f in inputs, g in resolved.inputs, e in xs do
    if (c.inputHint f).isSome then continue
    let some ty := g.type.bind s.calls.storageType? | continue
    unless aggregate ty do continue
    if needsReceiver s.shapes ty e then return true
    -- Leave callee parameters free. An alias of T shares its key,
    -- while U can have the same concrete storage independently.
    let role := fun (arg : Source.Formal) =>
      arg.type.bind fun t => (s.calls.typeScope.resolve c.typeParams (unanchored t)).toOption.map Core.Ty.referent
    if let some key := role f then
      if inputs.any (fun peer => peer.name != f.name && role peer == some key) then return true
  return false

/-- Give the other elements of an inferred array one fully typed peer. -/
def arrayArguments (elems : Array Expr) (field : String) : Compile Unit := do
  let s ← get
  let some ty := s.calls.storageType? field | return
  unless aggregate ty && elems.any (needsReceiver s.shapes ty) do return
  if let some (t,args) := elems.findSome? (typedPeer? s ty) then specialization t args true

/-- The draft inferred constructor arguments after unfolding aliases. A
    field could match at storage level while supplying a different key. -/
def constructor (hint : Expr → Compile String) (t : Token) (inferred packing : Bool)
    (result : String × List (Expr × String)) : Compile Unit := do
  let ctx ← get
  applicationTarget t t.text
  if let [owner,_] := t.text.splitOn "." then
    let site := Lean.toJson (ctx.cursor.path,t.line,t.column)
    let role := Lean.toJson (owner,ctx.cursor.shadows owner,t.migrationRows)
    dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "case_owner",site,role]).compress)
    pure ()
  dbg_trace (syntaxRead ctx.cursor.path t)
  unless inferred do
    -- The draft destination can supply alias keys that vanish from
    -- the storage type used to specialize the surrounding worker.
    unless packing do return
    let .ok (owner,args) := Core.typeApplication result.1 | return
    let some (params,body) := ctx.calls.typeScope.alias? owner | return
    if (ctx.calls.nominals.resolve t.text == owner || qualifiedCase ctx owner t.text) &&
        params.any (fun p => !needsTypeArgument [p] body.spelling) then
      specialization t args true
    return
  let mut pin := false
  for (e,field) in result.2 do
    inferredField hint e field
    if field.contains '<' then
      let some stored := ctx.calls.storageType? field | continue
      -- A nested hint can be provisional. Only packing commits the peer key.
      if packing && aggregate stored && needsReceiver ctx.shapes stored e then
        pin := true
        continue
      let raw : Core.TypeScope := {}
      if (raw.resolve ctx.calls.parameters field).toOption == some stored then continue
      -- A computed peer can lose its alias or look like a loan during inference.
      if let .ok actual _ := hint e ctx then
        if field == actual then continue
      pin := true
  if let .ok (_,args) := Core.typeApplication result.1 then specialization t args pin

/-- On retry, the draft could erase a lexical match such as Ignore<u8>.
    Recover all the chosen parameters from the specialized signature. -/
private def typeArguments (t : Token) (c resolved : Callable) (evidence : Array (Source.Formal × String))
    (pinInputs : Bool) : Compile Bool := do
  let s := (← get).calls
  if c.typeParams.isEmpty || !resolved.typeParams.isEmpty then return false
  -- A vacant output can carry an applied alias just like a live input.
  let declaredType := fun (f : Source.Formal) =>
    unanchored ((f.type <|> c.frame.resultType f.name).getD "word")
  let nested := evidence.filter fun (f,_) =>
    let ty := declaredType f
    !c.typeParams.contains ty && needsTypeArgument c.typeParams ty
  -- A receiver can select a different name for this producer. Its
  -- specialization also supplies keys omitted by the result type.
  let results := (c.successResults.zip resolved.successResults).filterMap fun (f,g) =>
    f.type.filter fun ty => needsTypeArgument c.typeParams ty && (g.type.bind s.storageType?).any aggregate
  if nested.isEmpty && !pinInputs && results.isEmpty then return false
  let scope := s.typeScope
  let raw : Core.TypeScope := {}
  let bindings := fun (f : Source.Formal) (ty : String) => do
    let declared ← raw.resolve c.typeParams (declaredType f)
    let supplied ← raw.resolve s.parameters (unanchored ty)
    -- A place can supply a reference input without an explicit borrow.
    let supplied := if (declared matches .ref ..) && !(supplied matches .ref ..) then
      Core.Ty.ref supplied else supplied
    Core.Check.inferCallBinding "" [] declared supplied
  let arguments := fun (specialized : Callable) => Id.run do
    let mut env := []
    for f in c.inputs ++ c.successResults, g in specialized.inputs ++ specialized.successResults do
      if let some ty := g.type then
        if let .ok bs := bindings f ty then env := bs ++ env
    return env
  let chosen := arguments resolved
  let physical := (c.inferStorage evidence s.associated scope s.parameters).toOption.getD resolved
  let actual := arguments physical
  let different := fun (n : String) (a : Core.Ty) =>
    (chosen.lookup n).any fun b => s.storageType? a.spelling != s.storageType? b.spelling
  -- Core could select I = u16 while Surface recorded Mark<u8> at
  -- the destination. The two results have the same representation.
  let outputs := resolved.successResults.zip physical.successResults
  let differs := physical.typeParams.isEmpty && actual.any (fun (n,a) => different n a) &&
      outputs.all fun (f,g) => f.type.bind s.storageType? == g.type.bind s.storageType?
  let retain := differs && outputs.any fun (f,g) => f.type != g.type
  let env := if differs then actual else chosen
  let some args := c.typeParams.mapM fun n => (env.lookup n).map Core.Ty.spelling | return false
  let pin := pinInputs || differs || nested.any fun (f,ty) =>
    let bs := (bindings f ty).toOption.getD []
    let declared := declaredType f
    -- An inferred field may have supplied just the storage type,
    -- losing a parameter written in the original alias.
    let lost := (scope.resolve c.typeParams declared).toOption.any fun stored =>
      c.typeParams.any fun n =>
        -- A parameter alias could skip a written application in
        -- favor of a later match with the same storage.
        let skipped := stored == .var n && (chosen.lookup n).any fun value =>
          (value matches .named _ (_ :: _)) && value.spelling != ty &&
            (ty.back == '>' || (scope.alias? ty).isSome) &&
            (c.inputs.dropWhile (·.name != f.name)).tail.any (fun g => needsTypeArgument [n] (declaredType g))
        -- A computed peer can change a lexical match that has no storage evidence.
        needsTypeArgument [n] declared &&
          (!needsTypeArgument [n] stored.spelling || (skipped && (bs.lookup n).isNone))
    lost || bs.any fun (n,a) => different n a
  let incomplete := results.any fun ty => c.typeParams.any fun p => !needsTypeArgument [p] ty
  specialization t args (pin || incomplete) (!results.isEmpty)
  return retain

private def binding (dest : Token) (ty : String) (retain : Bool) (introduced : Nat) (site : Site) :
    Compile Unit := do
  let at_ := Lean.toJson ((← get).cursor.path,dest.line,dest.column)
  let info := Lean.toJson (ty,retain,introduced,site.migrationRows)
  dbg_trace ("VIVE491 " ++ (Lean.Json.arr #[.str "alias_binding",at_,info]).compress)

private def wordLoans (hint : Expr → Compile String) : Expr → Compile Bool
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => do
    if ← wordLoans hint a then wordLoans hint b else pure false
  | .name _ => pure false
  | e => do return (← get).calls.storageType? (← hint e) == some (.ref .word)

/-- Keep the copy made by an inferred word choice before a later edit. -/
def inferredChoice (hint : Expr → Compile String) (e : Expr) (ty : String) (dest : Option Token) :
    Compile String := do
  unless e matches .call {text := "if word", ..} _ do return ty
  let copied ← if (← get).shapes.isWord ty then wordLoans hint e else pure false
  if let some n := dest then binding n ty copied 1 e.site
  else if copied then preserve e.site ty
  return ty

/-- An erased result can retain a different lexical argument at the caller.
    A selected ordinary worker supplies the other cases of the same binding. -/
def aliasArguments (t : Token) (c resolved : Callable) (evidence : Array (Source.Formal × String))
    (targets : Option (Array (Option (Token × Bool)))) (pinInputs : Bool := false) : Compile Unit := do
  let retain ← typeArguments t c resolved evidence pinInputs
  if let some slots := targets then
    for f in resolved.successResults, slot in slots do
      if let some (dest,lexical) := slot then
        binding dest (f.type.getD "word") retain (if lexical then slots.size else 0) t.toSite
  else if retain then
    if let [f] := resolved.successResults then
      if let some ty := f.type then preserve t.toSite ty

end Vive.Surface.Frame.Numbers
