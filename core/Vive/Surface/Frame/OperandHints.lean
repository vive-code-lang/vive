-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Variables
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.ConstructorShape

/-! Operand types before evaluation, shared by calls and constructors. -/
namespace Vive.Surface.Frame

/-- Lexical evidence available before evaluating an operand. -/
structure OperandContext (m : Type → Type) where
  calls : Callables
  shapes : RecordShapes
  groups : Source.InputGroups
  declared : Expr → Option String
  target : Token → m String

/-- An operand can supply its ordinary type when no place fixes the context. -/
structure OperandHints (m : Type → Type) (α : Type) extends OperandContext m where
  term : α → Expr
  ordinary : α → m String

/-- A fixed operand wins. Otherwise a decimal defaults to f64,
    a negative integer literal to i64, and other integers to word. -/
private inductive Evidence where
  | typed | floating
  | digits (signed hidden : Bool)

/-- A forwarded place can supply a type. Only a written expression
    needs the recursive query on the original syntax. -/
private def writtenOperands? (groups : Source.InputGroups) (roles : Option Source.LogicalCall)
    (slots : List α) (name : α → String) (args : List Expr) (receiver : Option Expr := none) :
    Option (List (α × Expr × Option {x // x ∈ args})) := do
  let operands := args.attach.map fun x => (x.val,some x)
  let operands := receiver.elim operands fun e => (e,none) :: operands
  unless args.any rangeArgument do return slots.zip operands
  let operands ← (groupArguments groups roles operands slots Prod.fst (fun x e => (e,x.2))
    (fun e _ => (e,none)) name (fun _ _ => "")).toOption
  if !groups.widths.isEmpty && !operands.any (rangeArgument ·.1) then return slots.zip operands
  let named := fun (e,source) => (namedArgument? e).map fun (t,v) => (t,some (v,source))
  let positional := operands.filter fun x => (named x).isNone
  let (front,range?,missing,tail) ← match alignArguments positional slots (fun x => (operandRange? x.1).isSome) with
    | .invalid => none
    | .direct => some (positional,none,slots.drop positional.length,[])
    | .gap head gap middle last => some (head,some gap,middle,last)
  let names := inputLabels roles
  let supply := fun _ key => some <| range?.map fun x =>
    match x.1 with
    | .name t => (Expr.name {t with text := key},none)
    | .field b t => (Expr.field b {t with text := key},none)
    | _ => x
  let middle ← selectOverrides (inputLabel names ∘ name) supply (fun _ => none) missing (operands.filterMap named) #[]
  return (slots.zip (front.map some ++ middle.toList ++ tail.map some)).filterMap fun (f,x) => x.map (f,·)

private def appliedParameter (params : List String) (spelling : String) :=
  let ty := unanchored spelling
  ty.back == '>' && needsTypeArgument params ty

private def Evidence.join : Evidence → Evidence → Evidence
  | .typed, _ | _, .typed => .typed
  | .floating, _ | _, .floating => .floating
  | .digits a x, .digits b y => .digits (a || b) (x || y)

variable {m : Type → Type} [Monad m]

section
variable (h : OperandContext m)

private abbrev OperandContext.scalarLoan? := h.shapes.scalarLoan?

private abbrev Callables.writtenArguments (s : Callables) :=
  AliasScope.writtenArguments s.aliasScope s.parameters

private def scalarRead (ty : Core.Ty) := ty.isScalar || (ty matches .var _)

private def Callables.readType? (s : Callables) (c : Callable) (f : Source.Formal) : Option Core.Ty := do
  guard (c.mode f matches .read | .value)
  f.type.bind (s.formalType? c)

private def NamedConstructor.spelling (c : NamedConstructor) :=
  (c.written? <|> c.tag).getD ".(...)"

private abbrev Callables.hasArguments (s : Callables) :=
  AliasScope.hasArguments s.aliasScope

private def Callables.erasesArguments (s : Callables) :=
  s.aliasScope.any (fun scope => !scope.erasing.get.isEmpty)

private def bindingArm (a b : Expr) := if a matches .name _ then a else b

/-- A reference choice keeps the first arm's type spelling. A value
    choice reads each scalar referent at its own type. -/
private def OperandContext.valueArms? (a b : Expr) (x y : String) : Option (String × String) := do
  let left := h.scalarLoan? x
  let right := h.scalarLoan? y
  if let (some l, some r) := (left, right) then
    guard ((bindingArm a b matches .name _) || !h.calls.inlineResult l r)
  return (left.getD x,right.getD y)

/-- An arm with the selected storage can supply written type arguments. -/
private def OperandContext.scalarChoice (a b : Expr) (x y : String) : String := Id.run do
  if x == y then return x
  let sx := h.shapes.scalar? x
  let sy := h.shapes.scalar? y
  if sx.isNone && sy.isNone then
    if h.calls.parameters.contains x && h.calls.storageType? y == some (.var x) then return y
    return x
  let application := fun storage =>
    if sx == storage && h.calls.hasArguments x then some x
    else if sy == storage && h.calls.hasArguments y then some y
    else none
  if sx == sy && !h.calls.aliases.isEmpty then
    if let some t := application sx then return t
  let left := h.shapes.resolvedNumberType h.calls.storageType? x sx
  let right := h.shapes.resolvedNumberType h.calls.storageType? y sy
  let ty := if left == "bool" && right == "bool" then "bool"
    else (h.shapes.selectionType? a b left right).getD "word"
  if sx == sy || h.calls.aliases.isEmpty then return ty
  return (application (h.shapes.scalar? ty)).getD ty

/-- Choose the first written application whose storage is the result type. -/
private def OperandContext.typedNumber (result x y : String) : String := Id.run do
  if !h.calls.erasesArguments || (x == result && y == result) then return result
  let fits := fun t => h.calls.hasArguments t &&
    (t == result || (h.shapes.scalar? t).any fun k => some k == h.shapes.scalar? result)
  if fits x then return x
  return if fits y then y else result

@[inline] private def OperandContext.binaryScalar (op : String) (a b : Expr) (x y : String)
    (mixed := true) : String :=
  if op == "^" && h.shapes.boolean x && h.shapes.boolean y then "bool"
  else if h.calls.erasesArguments && (x == y || (b matches .literal ..) || (decimalAtom? b).isSome) &&
      h.calls.hasArguments x && (h.shapes.bitType? x).isSome then x
  else h.typedNumber (h.shapes.operandType a b x y (mixed && commonArithmetic op)) x y

private def Callables.prefers (s : Callables) (old next : String) : IntegerFit → Bool
  | .identity => s.hasArguments next && !s.hasArguments old
  | .wider _ => true
  | .checked => false

/-- Keep the selected scalar spelling in each group ahead of its
    other inputs. Consult places first for structured storage. -/
private def OperandContext.spellings (inputs : Array (Expr × String × α))
    (param : α → Option String) (callee : Option Callable := none) : List α := Id.run do
  let types := fun (xs : List (Expr × String × α)) => xs.map (·.2.2)
  if inputs.size ≤ 1 then return types inputs.toList
  let mut selected : Std.HashMap String String := {}
  let mut keyed := []
  for row@(_,t,x) in inputs do
    let key := if h.shapes.isScalar t then param x else none
    keyed := (key,row) :: keyed
    let some p := key | continue
    if let some u := selected[p]? then
      unless u != t && h.calls.prefers u t (h.shapes.integerFit (some u) (some t)) do continue
    selected := selected.insert p t
  let (early,late) := keyed.reverse.partition fun (p,_,t,_) => p.all fun k => selected[k]? == some t
  let rows := early.map Prod.snd
  let rest := types (late.map Prod.snd)
  if let some c := callee then
    if c.inputs.any (fun f => f.type.any (appliedParameter c.typeParams)) then return types rows ++ rest
  let (places,computed) := rows.partition fun (e,t,_) =>
    h.shapes.isInteger t || (h.declared e).isSome
  let fields := fun (xs : List (Expr × String × α)) =>
    if callee.isNone then
      let (written,plain) := xs.partition fun (_,t,_) => h.shapes.isInteger t || h.calls.hasArguments t
      types written ++ types plain
    else types xs
  return fields places ++ fields computed ++ rest

/-- Matched method inputs include the receiver. An indexed receiver
    is already the first argument in the syntax. -/
private def OperandContext.lexicalCallee? (t : Token)
    (args : List Expr) : m (Option (Callable × Option Expr)) := do
  if t.isIntrinsic || t.isConstructor then return none
  let lookup := fun name => (h.calls.lookup name).toOption.join
  if let some method := t.indexedMethod? then
    return do
      let ty ← h.declared (Expressions.storedReceiver (← args.head?))
      let target ← h.calls.methodTarget? t.toSite ty method
      return (← lookup target,none)
  unless t.isReceiver do
    if let some c := lookup (← h.target t) then return some (c,none)
  return do
    let (key,member,types) ← qualifiedMember? t.text
    let root :: fields := key.splitOn "." | none
    guard (!h.calls.moduleQualifier t.toSite root)
    let owner := Expr.name {t with text := root}
    let e := fields.foldl (fun e f => .field e (t.toSite.token f)) owner
    let ty ← h.declared e
    let target ← h.calls.methodTarget? t.selectorSite ty (member ++ types)
    return (← lookup target,some e)

/-- Query only written type evidence for an input that carries no
    parameter in storage. Reuse the ordinary signature matcher when
    a forwarding or extracting function returns an open shape. -/
private def OperandContext.aliasInput? (h : OperandContext m) : Expr → m (Option String)
  | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x | .propagate _ x => h.aliasInput? x
  | .call {text := "if word", ..} ⟨[_,x,y]⟩ => do
    let a ← h.aliasInput? x
    let b ← h.aliasInput? y
    let some a := a | return b
    let some b := b | return some a
    let some (a,b) := h.valueArms? x y a b | return some a
    return some (h.scalarChoice x y a b)
  | .boolean .. => pure (some "bool")
  | e@(.unary op x) => do
    if op.text == "!" then return some "bool"
    unless arithmeticInput e do return h.declared e
    let t := (← h.aliasInput? x).map (h.shapes.numberType h.calls.storageType?)
    return if op.text == "-" then t.map arithmeticType else t
  | e@(.binary op x y) => do
    if predicateSyntax e then return some "bool"
    let number := h.shapes.numberType h.calls.storageType?
    Expr.foldInfix arithmeticOperator op x y (fun arg _ => h.aliasInput? arg) fun op x y first second => do
      let a := first.map number
      if (IntegerOp.shift? op.text).isSome then return a.map arithmeticType
      let b := (← second).map number
      let some t := a <|> b | return none
      return some (h.binaryScalar op.text x y (a.getD t) (b.getD t))
  | .call {text := "[]", ..} ⟨args⟩ => do
    let mut rows := #[]
    for x in args.attach do
      let some raw ← h.aliasInput? x.val | continue
      let t := (h.scalarLoan? raw).getD raw
      rows := rows.push (x.val,t,t)
    let some ty := (h.spellings rows (fun _ => some "")).head? | return none
    let .ok item := Core.parseTy h.calls.parameters ty | return none
    return some (h.calls.spelling (.array args.length item))
  | e@(.field parent field) => do
    if let some ty := h.declared e then return some ty
    let some ty ← h.aliasInput? parent | return none
    return (h.shapes.project ty [field.text]).toOption
  | e@(.index parent ..) => do
    if let some ty := h.declared e then return some ty
    let some ty ← h.aliasInput? parent | return none
    return (h.calls.indexedElement? h.shapes ty).map Prod.snd
  | .call t ⟨args⟩ => do
    if let .fromBits ty := t.role then return some ty
    let some (c,receiver) ← h.lexicalCallee? t args | do
      let target ← h.target t
      let bound := fun n => pure (!t.isConstructor && h.calls.contains n)
      if let some ty ← h.shapes.numericConstructor? h.calls.nominals bound target then return some ty
      let some (name,.named ctor) := constructorType? h.shapes h.calls t none | return none
      unless ctor.needsInference do return some name
      let .ok fields := ctor.shape.fields ctor.spelling ctor.tag | return none
      let roles := constructorCall? ctor.shape.constructorDefaults
      let some slots := writtenOperands? h.groups roles fields Prod.fst args | return none
      let ps := ctor.shape.parameters
      let mut rows := #[]
      let mut hidden := []
      for ((_,field),e,source) in slots do
        unless needsTypeArgument ps field do continue
        let some raw ← if let some x := source then h.aliasInput? x.val else pure (h.declared e) | continue
        let t := (h.scalarLoan? raw).getD raw
        let .ok known := h.calls.writtenArguments ps field t | continue
        let stored := if ps.contains field then [field] else
          ((h.calls.typeScope.resolve ps field).toOption.map Core.TypeGrowth.variables).getD [] |>.map Prod.fst
        let (visible,omitted) := known.partition fun (p,_) => stored.contains p
        let arg := if h.shapes.isScalar t then visible.head?.map (h.calls.spelling ∘ Prod.snd) else none
        rows := rows.push (e,arg.getD t,visible)
        hidden := hidden ++ omitted
      let bound := (h.spellings rows (fun xs => xs.head?.map Prod.fst)).flatten ++ hidden
      -- The remaining parameters are irrelevant when a different field
      -- supplies the matched type. Keep them symbolic during this query.
      let values := ps.map fun p => (bound.lookup p).getD (.var (Core.TypeExpr.parameterPrefix ++ p))
      return some (h.calls.spelling (.named ctor.family values))
    let [out] := c.successResults | return none
    let some ty := out.type | return none
    let ty := unanchored ty
    if c.typeParams.isEmpty || (h.calls.formalType? c ty).all Core.TypeGrowth.isGround then return some ty
    let some slots := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args receiver | return none
    let mut provided := #[]
    for (f,e,source) in slots do
      unless f.type.any (needsTypeArgument c.typeParams) do continue
      let some actual ← if let some x := source then h.aliasInput? x.val else pure (h.declared e) | continue
      let actual := if (h.calls.readType? c f).any scalarRead then (h.scalarLoan? actual).getD actual else actual
      provided := provided.push (e,actual,(f,actual))
    let param := fun (f : Source.Formal) => do
      let .var p ← f.type.bind (h.calls.formalType? c) | none
      return p
    let inputs := (h.spellings provided (param ∘ Prod.fst) (some c)).toArray
    let .ok instance_ := h.calls.inferStorage c inputs | return none
    if c.frame.member.isSome && !instance_.typeParams.isEmpty then return none
    return instance_.successResults.head?.bind (·.type)
  | e => pure (h.declared e)
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

private def OperandContext.erasedInput (params : List String)
    (decl : String) (e : Expr) : m Evidence := do
  let some raw ← h.aliasInput? e | return .digits false true
  let raw := unanchored raw
  unless h.calls.hasArguments raw do return .digits false false
  let .ok known := h.calls.writtenArguments params decl ((h.scalarLoan? raw).getD raw) | return .digits false true
  if params.all (fun p => (known.lookup p).isSome) then return .typed
  return .digits false true

/-- Collect the written operands that can determine an open result.
    A fixed place or a matched type argument settles the query. -/
private def OperandContext.resultOperands? (t : Token) (args : List Expr) :
    m (Option (List {x // x ∈ args} × Evidence)) := do
  let neutral := Evidence.digits false false
  let all := fun k => if args.any (fun e => (h.declared e).isSome) then none else some (args.attach,k)
  if t.floatIntrinsic?.isSome then return all .floating
  if t.text == "[]" then return all neutral
  let some (c,receiver) ← h.lexicalCallee? t args | return none
  if c.typeParams.isEmpty then return none
  let [out] := c.successResults | return none
  let some ty := out.type.bind (h.calls.formalType? c) | return none
  let params := (Core.TypeGrowth.variables ty).map Prod.fst
  if params.isEmpty then return none
  if c.inputs.all (·.type == out.type) && !args.any rangeArgument then
    return if receiver.isSome then none else all neutral
  let some slots := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args receiver | return none
  -- An implementation fixes the result. Only Self is needed here.
  if c.frame.member.isSome then
    if let some (_,e,_) := slots.head? then
      if let some ty := (← h.aliasInput? e).bind h.calls.storageType? then
        if (c.implementation? h.calls.associated ty.referent).isSome then return none
  let mut peers := #[]
  let mut k := neutral
  for (f,e,source) in slots do
    let some decl := f.type | continue
    if f.type == out.type || (h.calls.formalType? c decl).any
        (fun ty => ty.anyTerm fun | .var p => params.contains p | _ => false) then
      if let some x := source then peers := peers.push x
      else if let some signed := literalSign? e then k := k.join (.digits signed false)
      else return none
    else if appliedParameter params decl then
      k := k.join (← h.erasedInput params decl e)
      if k matches .typed then return none
  return some (peers.toList,k)

private def OperandContext.evidence (h : OperandContext m) : Expr → m Evidence
  | .binary {text := ":", ..} (.name _) x => h.evidence x
  | .unary {text := "..", ..} e | .propagate _ e => h.evidence e
  | e@(.unary op x) => do
    if negativeAtom e then return .digits true false
    if op.text == "~" || op.text == "-" then return ← h.evidence x
    return .typed
  | .binary op x y => do
    unless arithmeticOperator op.text do return .typed
    Expr.foldInfix arithmeticOperator op x y (fun arg _ => h.evidence arg) fun op _ _ left right => do
      if left matches .typed then return left
      if (IntegerOp.shift? op.text).isSome then return left
      return left.join (← right)
  | .call {text := "if word", ..} ⟨[_,x,y]⟩ => do
    let left ← h.evidence x
    if left matches .typed then return .typed
    return left.join (← h.evidence y)
  | .literal .. => pure (.digits false false)
  | .name t => pure (if t.isDecimal then .floating else .typed)
  | .call t ⟨args⟩ => do
    if t.intrinsic "static" then return .floating
    if t.text == "." then return .digits false false
    let some (peers,initial) ← h.resultOperands? t args | return .typed
    let mut k := initial
    for x in peers do
      k := k.join (← h.evidence x.val)
      if k matches .typed then return k
    return k
  | _ => pure .typed
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

/-- An ordinary call accepts an expected result type directly. A
    compound expression needs a receiving place to carry that width. -/
def resultCall : Expr → Bool
  | .call t _ | .propagate _ (.call t _) =>
    t.text != "if word" && !t.isIntrinsic && !t.isConstructor
  | _ => false

/-- Calls can still inherit a peer's type through arithmetic or a
    choice. Pure integer expressions already have a literal rule. -/
private def OperandContext.callEvidence (e : Expr) : m Evidence := do
  match e with
  | .unary .. | .binary .. | .call {text := "if word", ..} _ =>
    if contextualInteger e then return .typed
    return ← h.evidence e
  | .call t _ | .propagate _ (.call t _) =>
    unless resultCall e || t.floatIntrinsic?.isSome do return .typed
    return ← h.evidence e
  | _ => return .typed

private def Evidence.floatContext (k : Evidence) (e : Expr) : Bool :=
  match k with
  | .typed => false
  | .floating => true
  | _ => resultCall e

private def Evidence.integer (k : Evidence) := k matches .digits ..

private def Evidence.width (k : Evidence) := if k matches .digits true _ then "i64" else "word"

/-- An inferred integer that differs from the literal default is fixed
    by the producer, even when its input stores no such parameter. -/
private def OperandContext.atWidth (k : Evidence) (ty : String) : Evidence :=
  if (k matches .digits _ true) && !h.calls.inlineResult k.width ty then .typed else k

@[inline] def OperandContext.contextualCall (e : Expr) : m Bool := do
  return (← h.callEvidence e).floatContext e

/-- The expected argument keeps its type spelling. A word receiver can
    encode a Boolean result. Untyped arithmetic or a choice can initialize
    a temporary at the precision of a borrowed scalar. -/
@[inline] def OperandContext.inputReceiver? (c : Callable) (e : Expr) (f : Source.Formal)
    (hint : Option String) : m (Option String) := do
  let ty := c.inputType? h.calls h.shapes e f hint
  let choice := e matches .call {text := "if word", ..} _
  if arithmeticInput e || choice then
    if let some target := ty <|> hint then
      let loan := h.scalarLoan? target
      if choice && h.shapes.isWord (loan.getD target) then return some "word"
      if let some scalar := loan then
        unless (← h.callEvidence e) matches .typed do return some scalar
  return ty

/-- A scalar slot preserves the width and written arguments of a
    computed operand. A call can accept the result hint directly. -/
@[inline] def OperandContext.needsInputSlot (e : Expr) (ty : String) : m Bool := do
  let some carrier := h.shapes.scalar? ty | return false
  if carrier == .boolean || h.shapes.integerCarrier carrier false then return !(e matches .name _)
  if arithmeticInput e && h.calls.erasesArguments && h.calls.hasArguments ty then return true
  if carrier == .word then return false
  if (decimalAtom? e).isSome || contextualFloat e then return true
  if resultCall e then return false
  h.contextualCall e

/-- A receiver can supply a width only if the first data operand is
    a literal, a decimal or a call. -/
def contextualHead : Expr → Bool
  | .unary _ x | .binary _ x _ | .propagate _ x => contextualHead x
  | .name t => t.isBase10
  | .literal .. | .call .. => true
  | _ => false

/-- Check the last operand before traversing the chain. A shift
    count cannot fix the width of the value being shifted. -/
private def takesPrecision : Expr → Bool
  | .binary op x y =>
    let fixed := match y with
      | .name t => !t.isBase10
      | .field .. | .index .. => true
      | _ => booleanSyntax y
    (!fixed || (IntegerOp.shift? op.text).isSome) && contextualHead x
  | e => contextualHead e

/-- A call may spell the literal default with an applied alias such as Same<word>. -/
private def OperandContext.defaultInteger (ty : String) :=
  ty == "word" || ty == "i64" || (ty.back == '>' &&
    (h.shapes.scalar? ty).any fun t => t == .word || t == .integer (.structural (.full ⟨true,.u64⟩)))

/-- A float target can receive a bare decimal or floating arithmetic whose
    precision is still open. Integer subexpressions keep their own domain. -/
@[inline] def OperandContext.untypedFloat (e : Expr) : m Bool := do
  return (decimalAtom? e).isSome || ((← h.evidence e) matches .floating)

def OperandContext.untypedInteger (e : Expr) (ty : Option String := none) : m Bool := do
  unless takesPrecision e do return false
  if contextualInteger e then return true
  let k ← h.callEvidence e
  return (ty.elim k (h.atWidth k)).integer

/-- A checked conversion evaluates typed operands at their own width.
    Predicates and literal arithmetic can use the receiving slot. -/
def OperandContext.checkedPayload (ty : String) (e : Expr) : m Bool := do
  if !h.shapes.isInteger ty || (e matches .boolean ..) ||
      (predicateSyntax e && (h.shapes.predicateForm? ty).isSome) then return false
  if e matches .binary .. | .unary .. then return !(← h.untypedInteger e)
  return !contextualInteger e

def OperandContext.booleanType? (other : Expr) (peer : m String) (target : m (Option String)) : m (Option String) := do
  if let some sign := literalSign? other then
    return (← target) <|> if sign then some "i64" else none
  if booleanSyntax other then return ← target
  let ty ← peer
  if ty == "bool" then return ← target
  if takesPrecision other && h.defaultInteger ty then
    if (h.atWidth (← h.callEvidence other) ty).integer then return (← target) <|> some ty
  return some ty

private def OperandContext.integerWidth? (k : Evidence)
    (other : Expr) (peer : String) (target : Option String) : m (Option String) := do
  if h.shapes.boolean peer then
    return target.filter h.shapes.isInteger <|> some k.width
  unless h.shapes.isInteger peer do return none
  if !takesPrecision other || !h.defaultInteger peer then return some peer
  let otherKind := h.atWidth (← h.evidence other) peer
  if otherKind matches .typed then return some peer
  return target.filter h.shapes.isInteger <|> some (k.join otherKind).width

/-- A fixed integer operand wins over the receiver. A decimal can use
    the receiver's precision while pure integer arithmetic keeps its domain. -/
def OperandContext.peerType? (e other : Expr)
    (own peer : m String) (target : m (Option String)) : m (Option String) := do
  unless takesPrecision e do return none
  let k ← h.callEvidence e
  if k matches .digits _ true then
    let ty ← own
    if (h.atWidth k ty matches .typed) && h.shapes.isInteger ty then return none
  let explicit := contextualFloat e || k.floatContext e
  if explicit || k.integer || (decimalAtom? e).isSome then
    let dst ← target
    let fp := dst.bind h.shapes.floatName?
    if explicit && fp.isSome then return fp
    let y ← peer
    if let some ty := h.shapes.floatName? y then
      return if explicit || (decimalAtom? e).isSome then some (fp.getD ty) else none
    if k.integer then return ← h.integerWidth? k other y dst
  if !integerAtom e && contextualInteger e then
    let ty ← peer
    if h.defaultInteger ty then
      if let some dst ← target then
        if ← h.untypedInteger other (some ty) then return (some dst).filter h.shapes.fixedInteger
    return (some ty).filter h.shapes.fixedInteger
  return none

private def OperandContext.integerContext?
    (a b : Expr) (x y : String) (target : Option String := none) : m (Option String) := do
  for (e, other, ty, peer) in [(a,b,x,y), (b,a,y,x)] do
    if takesPrecision e && h.defaultInteger ty then
      let k := h.atWidth (← h.callEvidence e) ty
      if k.integer then return ← h.integerWidth? k other peer target
  return none

def OperandContext.selection?
    (a b : Expr) (left right : m String) (target : Option String := none) : m (Option String) := do
  if let some ty := target.bind h.shapes.floatName? then return some ty
  let x ← left
  let y ← right
  if let some ty ← h.integerContext? a b x y target then return (some ty).filter h.shapes.fixedInteger
  return h.shapes.selectionType? a b x y target

@[inline] def OperandContext.binaryType (op : String) (a b : Expr) (x y : String) : m String := do
  -- Matching hints or a plain literal need no widening, even for min and max.
  let mixed := x != y && !(b matches .literal ..) && !(a matches .literal ..)
  if mixed then
    if let some ty ← h.integerContext? a b x y then return h.typedNumber ty x y
    if extremum op then return h.typedNumber ((h.shapes.selectionType? a b x y).getD "word") x y
  return h.binaryScalar op a b x y mixed

/-- A bare name supplies its scalar value in a fresh binding. -/
def OperandContext.boundType (e : Expr) (ty : String) :=
  if e matches .name _ then (h.scalarLoan? ty).getD ty else ty

private def OperandContext.scalarValue (e : Expr) (ty : String) :=
  if e matches .unary .. then ty else (h.scalarLoan? ty).getD ty

/-- A named arm already supplies its scalar value. Explicit loans
    and choices that can keep a loan need a numeric receiver. -/
def needsNumberSlot : Expr → Bool
  | .unary {text := "&", ..} (.name _) => true
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => !(bindingArm a b matches .name _)
  | _ => false

def OperandContext.choiceType (a b : Expr) (x y : String) : m String := do
  if x == y then return h.boundType (bindingArm a b) x
  let some (x,y) := h.valueArms? a b x y | return x
  if x != y then
    if let some ty ← h.integerContext? a b x y then return ty
  return h.scalarChoice a b x y

end

private structure Peers (α : Type) where
  typed : Array α := #[]
  floats : Array α := #[]
  signed : Array α := #[]
  literals : Array α := #[]

private def Peers.groups (p : Peers α) := [p.typed,p.floats,p.signed,p.literals]

private def Peers.defaults (p : Peers α) := p.floats ++ p.signed ++ p.literals

variable {α : Type} (h : OperandHints m α)

private def OperandHints.addPeer (p : Peers β) (x : α) (v : β) : m (Peers β) := do
  match ← h.toOperandContext.evidence (h.term x) with
  | .typed => return {p with typed := p.typed.push v}
  | .floating => return {p with floats := p.floats.push v}
  | .digits true _ => return {p with signed := p.signed.push v}
  | .digits false _ => return {p with literals := p.literals.push v}

/-- A parameter used inside a structured input needs structural inference.
    Group the remaining operands by their complete parameter type. -/
private def barePeers (params : List String) (inputs : List β)
    (spelling : β → Option String) (resolve : String → Option Core.Ty) :
    List (String × List β) := Id.run do
  if let [p] := params then
    if inputs.all (fun pair => spelling pair == some p) then return [(p,inputs)]
  let mut groups := Std.HashMap.ofList (params.map fun p => (p,[]))
  for pair in inputs do
    let some ty := spelling pair | continue
    let some t := if groups.contains ty then some (.var ty) else resolve ty | return []
    if let .var p := t then
      if let some peers := groups[p]? then groups := groups.insert p (pair :: peers)
    else
      for (p,_) in Core.TypeGrowth.variables t do groups := groups.erase p
  return params.filterMap fun p => groups[p]?.map fun peers => (p,peers.reverse)

private def Callables.peerGroups (s : Callables) (c : Callable) (params : List String)
    (inputs : List (Source.Formal × α)) :=
  if c.frame.member.isSome then [] else barePeers params inputs (·.1.type) (s.formalType? c)

variable [MonadLiftT (Except String) m]

private structure PeerWidth (α : Type) where
  promotion : Option (String × List α) := none
  observed : List (α × String) := []

private def PeerWidth.record [BEq κ] [Hashable κ] (w : PeerWidth α) (key : α → κ)
    (known : Std.HashMap κ String := {}) : Std.HashMap κ String := Id.run do
  let mut result := known
  for (p,t) in w.observed do result := result.insert (key p) t
  if let some (t,converted) := w.promotion then
    for p in converted do result := result.insert (key p) t
  return result

/-- Reuse type queries in the same argument list. Repeating a computed
    peer's query can double the work at every nesting level. -/
private def OperandHints.withTypes (typeOf : β → Option String) :
    OperandHints m (β × α) :=
  ⟨h.toOperandContext,h.term ∘ Prod.snd,fun (k,x) => (typeOf k).elim (h.ordinary x) pure⟩

/-- Select storage and its first written application before contextualizing
    literals. Check each input against the final integer type,
    since two restricted ranges may share a wider third peer. -/
@[specialize] private def Callables.scalarPeers
    (s : Callables) (shapes : RecordShapes) (param : String) (peers : List β)
    (typeOf : β → m (Option String)) (floating := false) : m (PeerWidth β) := do
  let mut selected : Option (String × Core.Ty) := none
  let mut integer := !floating
  let mut shared := true
  let mut types := []
  let mut hints := []
  for peer in peers do
    let some ty ← typeOf peer | hints := peer :: hints; continue
    types := (peer,ty) :: types
    if selected.any (·.1 == ty) then continue
    let some carrier := shapes.scalar? ty | return { observed := types }
    -- A Boolean can join an integer group without choosing a width.
    unless shapes.integerCarrier carrier || (carrier matches .boolean) do
      unless s.erasesArguments do return { observed := types }
      integer := false
    let some (a,old) := selected | selected := some (ty,carrier); continue
    let fit := scalarFit old carrier false
    shared := shared && (fit matches .identity)
    unless integer || shared do return { observed := types }
    if s.prefers a ty fit then selected := some (ty,carrier)
  let some (t,kind) := selected | return {}
  unless (integer && !(kind matches .boolean)) || s.hasArguments t do return { observed := types }
  if shared then return ⟨some (t,hints), types⟩
  for (peer,ty) in types do
    if ty == t then continue
    match shapes.integerFit (some ty) (some t) with
    | .identity => pure ()
    | .wider _ => hints := peer :: hints
    | .checked =>
      let name := s.nominals.visible
      liftM (.error s!"'{param}' matches both '{name t}' and '{name ty}'. Convert the operands to one integer type." : Except String Unit)
  return ⟨some (t,hints), types⟩

private def OperandHints.typedPeer? (x : α) : m (Option String) := do
  let e := h.term x
  if let some t := h.declared e then return some t
  unless (← h.toOperandContext.evidence e) matches .typed do return none
  return some (← h.ordinary x)

/-- A handler's implicit roles constrain inference even when the
    caller supplies only the trailing places. -/
def Callables.slotHints (s : Callables) (c : Callable) (shapes : RecordShapes) (row : List (Source.Field × String))
    (typeOf : String → m (Option String)) : m (Std.HashMap String String) := do
  if c.typeParams.isEmpty then return {}
  let mut actuals := []
  for (field,x) in row do
    let .slot f := field | continue
    if c.mode f matches .read | .value then actuals := (f.name,← typeOf x) :: actuals
  let (_,first) :: rest := actuals | return {}
  unless rest.any (·.2 != first) do return {}
  let types := Std.HashMap.ofList actuals
  let inputs := c.inputs.map fun f => (f,types[f.name]?)
  let mut hints := {}
  for (p,peers) in s.peerGroups c c.typeParams inputs do
    unless peers matches _ :: _ :: _ do continue
    unless peers.all (·.2.isSome) do continue
    if let some (t,promoted) := (← s.scalarPeers shapes p peers (fun (_,ty) => pure ty.join)).promotion then
      for (f,_) in promoted do hints := hints.insert f.name t
  return hints

def Callable.widenInputs
    (c : Callable) (calls : Callables) (shapes : RecordShapes)
    (entry : List Source.Field) (args : List String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m (List String) := do
  unless entry.length == args.length do return args
  let row := entry.zip args
  let hints ← calls.slotHints c shapes row typeOf
  row.mapM fun
    | (.slot f,x) => c.widenInput shapes hints f x typeOf promote
    | (_,x) => pure x

private def OperandHints.valuePeers : OperandHints m α :=
  let value := h.toOperandContext.scalarValue
  {h with
    declared := fun e => (h.declared e).map (value e)
    ordinary := fun x => value (h.term x) <$> h.ordinary x}

private def OperandContext.lendsResult (h : OperandContext m) :
    Expr → m Bool
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => do
    if ← h.lendsResult a then return ← h.lendsResult b
    return false
  | .unary {text := "&", ..} _ => pure true
  | e@(.call t ⟨args⟩) | e@(.propagate _ (.call t ⟨args⟩)) => do
    unless resultCall e do return false
    let some (c,_) ← h.lexicalCallee? t args | return false
    let [out] := c.successResults | return false
    return (out.type.bind (h.calls.formalType? c) matches some (.ref _))
  | _ => pure false

/-- A scalar can have fixed storage even while its type arguments are
    open. Keep a matching spelling and lend or widen at that precision. -/
private def OperandHints.scalarInput? (c : Callable) (f : Source.Formal) (x : α) : m (Option String) := do
  let e := h.term x
  if (e matches .unary ..) && !arithmeticInput e then return none
  let some formal := h.calls.readType? c f | return none
  let arith := arithmeticInput e && h.calls.erasesArguments
  if let .ref t := formal then
    if arith && scalarRead t then
      if let some ty ← h.typedPeer? x then
        if h.calls.hasArguments ty && ((t matches .var _) || h.shapes.scalar? ty == some t) then return some ty
    unless t.isScalar && c.needsContext f e do return none
    return some (h.calls.spelling (if scalarInputSyntax e then t else formal))
  unless scalarRead formal do return none
  let applied := formal.isScalar && f.type.any (·.back == '>')
  let precision := if applied && c.needsContext f e then some (h.calls.spelling formal) else none
  let declared := h.declared e
  let computed := e matches .call .. | .propagate .. | .field .. | .index ..
  let some ty ← if declared.isSome then pure declared
    else if arith then h.typedPeer? x
    else if (computed && applied) || (← h.toOperandContext.lendsResult e) then
      some <$> h.ordinary x
    else pure none | return precision
  let loan := h.toOperandContext.scalarLoan? ty
  if applied then
    if computed && loan.isSome then
      unless (← h.toOperandContext.evidence e) matches .typed do return some (h.calls.spelling formal)
    if let some actual := h.shapes.scalar? (loan.getD ty) then
      if (scalarFit actual formal false).promotion?.isSome then return some (h.calls.spelling formal)
      if computed && h.calls.hasArguments ty && loan.isNone then return some ty
  return if arith then some ty else loan <|> precision

private def OperandHints.scalarInputs (c : Callable) (param : String) (inputs peers : List (Source.Formal × α))
    (hints : Std.HashMap String String := {}) : m (PeerWidth (Source.Formal × α)) := do
  let floating := c.declaredBounds.contains (.floating,param)
  if floating then
    unless h.calls.aliasScope.any (·.erasesFloat.get) do return {}
    -- With no earlier evidence, peerTypes visits all typed producers.
    if inputs.length == peers.length && hints.isEmpty &&
        peers.all (fun (_,x) => (h.declared (h.term x)).isNone) then return {}
  unless peers.all (fun (f,_) => c.mode f matches .read | .value) do return {}
  h.calls.scalarPeers h.shapes param peers (floating := floating) fun (f,x) =>
    if let some ty := hints[f.name]? then pure (some ty) else h.typedPeer? x

/-- Inferred fields and array elements have no destination. An all-literal
    integer row defaults to i64 if a value is signed, or word otherwise. -/
private def OperandHints.scalarRow (param : String) (peers : List β) (operand : β → α)
    (typeOf : β → m (Option String)) : m (PeerWidth β) := do
  let _ :: _ :: _ := peers | return {}
  let literals? := peers.foldlM (fun signed x => (literalSign? (h.term (operand x))).map (· || signed)) false
  if let some signed := literals? then return {promotion := some (if signed then "i64" else "word", [])}
  h.calls.scalarPeers h.shapes param peers typeOf

private def OperandHints.peerTypes (values : List α) : m (List String) := do
  let known := values.filterMap (h.declared ∘ h.term)
  unless known.isEmpty do return known
  if let [x] := values then return [← h.ordinary x]
  let mut p := {}
  for x in values do p ← h.addPeer p x x
  let peers := p.groups.find? (!·.isEmpty)
  (peers.getD #[]).toList.mapM h.ordinary

/-- An alias can carry arguments that later field and element
    projections use even when its representation omits them. -/
private def Callables.writtenValue? (s : Callables) (ty : String) (t : Core.Ty) : Option Core.Ty := do
  guard (!s.aliases.isEmpty && s.hasArguments ty && (t.isScalar || (t matches .array .. | .named .. | .var _)))
  (Core.parseTy s.parameters ty).toOption

/-- A known place or computed value supplies the type of the other
    elements. Shared octet views make a local table of byte descriptors. -/
def OperandHints.arrayType (values : List α) : m String := do
  let h := h.valuePeers
  let entries := values.mapIdx fun i x => (i,x)
  let width ← h.scalarRow "array element" entries Prod.snd (h.typedPeer? ∘ Prod.snd)
  let types ← match width.promotion with
    | some (t,_) => pure [t]
    | none =>
      let known := width.record Prod.fst
      (h.withTypes fun i => known[i]?).peerTypes entries
  let resolve : Except String String := do
    let first :: rest := types | throw "a fixed array needs at least one element"
    let scope ← h.calls.aliasScope.elim (pure {}) (·.get)
    let elementType := fun spelling => do
      let ty ← scope.resolve h.calls.parameters (unanchored spelling)
      if ty.isByteView && ty != .bytes then throw "a byte table needs an immutable bytes view for each row"
      return if ty matches .slice .octet | .view false .octet then Core.Ty.bytes else ty
    let element ← elementType first
    let mut written := h.calls.writtenValue? first element
    for next in rest do
      if first == next then continue
      let other ← elementType next
      unless element == other do
        let name := h.calls.nominals.visible
        throw s!"declare an array type for elements of both '{name first}' and '{name next}'"
      if written.isNone then written := h.calls.writtenValue? next element
    if element == .bytes then return "slice<bytes>"
    return h.calls.spelling (.array values.length (written.getD element))
  liftM resolve

private structure FieldTypes where
  storage : Core.TypeBindings.Env := []
  written : Core.TypeBindings.Env := []

private def NamedConstructor.bindField (c : NamedConstructor) (calls : Callables) (scope : Core.TypeScope)
    (types : FieldTypes) (decl : String) (formal : Core.Ty) (ty : String) : Except String FieldTypes := do
  let actual ← scope.resolve calls.parameters (unanchored ty)
  let storage ← Core.Check.inferCallBinding c.spelling types.storage formal actual
  let selected := {types with storage}
  unless hasUnbound types.written formal do return selected
  let some raw := calls.writtenValue? ty actual | return selected
  -- Match the written application. Its expansion may be a bare
  -- parameter even though only an argument supplies that parameter.
  let pattern ← if decl.back == '>' then Core.parseTy c.shape.parameters (unanchored decl) else pure formal
  if let .var p := pattern then return ⟨storage,(p,raw) :: types.written⟩
  let some aliases := calls.aliasScope | return selected
  let some (f,a) := aliases.inputs? scope formal pattern raw | return selected
  let mut written := types.written
  for (p,t) in AliasScope.capture calls.aliasScope calls.parameters [] f a do
    if (written.lookup p).isSome then continue
    let some chosen := storage.lookup p | continue
    if t != chosen && (scope.resolve calls.parameters (calls.spelling t)).toOption == some chosen then
      written := (p,t) :: written
  return ⟨storage,written⟩

private def NamedConstructor.matchField (c : NamedConstructor) (calls : Callables) (scope : Core.TypeScope)
    (types : FieldTypes) (decl ty : String) : Except String FieldTypes := do
  let mut found := types
  for (p,t) in ← calls.writtenArguments c.shape.parameters decl ty do
    if (found.storage.lookup p).isNone then found ← c.bindField calls scope found p (.var p) (calls.spelling t)
  return found

/-- Infer scalar fields as for a generic call. Other parameters first
    match declared places structurally, then computed fields. -/
private def NamedConstructor.infer
    (c : NamedConstructor) (h : OperandHints m α) (fields : List (String × String))
    (values : List α) : m (List Core.Ty) := do
  let calls := h.calls
  let scope ← liftM <| calls.aliasScope.elim (pure {}) (·.get)
  let bind := c.bindField calls scope
  let inputs := fields.zip values
  let resolve := fun (f : String) => scope.resolve c.shape.parameters (unanchored f)
  let scalar := h.valuePeers
  let mut lexical := fields.any (fun p => p.2.back == '>') && calls.erasesArguments
  let mut scalars : FieldTypes := {}
  let mut known : Std.HashMap String String := {}
  if inputs matches _ :: _ :: _ then
    for (param,peers) in barePeers c.shape.parameters inputs (fun pair => some pair.1.2) (fun f => (resolve f).toOption) do
      unless peers matches _ :: _ :: _ do continue
      if lexical && peers.all (fun x => (literalSign? (h.term x.2)).isSome) then continue
      let width ← scalar.scalarRow param peers Prod.snd fun ((_,f),x) => do
        let some raw ← scalar.typedPeer? x | return none
        if !lexical || f == param || !calls.hasArguments raw || !h.shapes.isScalar raw then return some raw
        let matched ← liftM <| calls.writtenArguments c.shape.parameters f raw
        return some ((matched.lookup param).elim raw calls.spelling)
      if let some (t,_) := width.promotion then
        scalars ← liftM <| bind scalars param (.var param) t
      else known := width.record (·.1.1) known
  let mut bindings := scalars
  let mut p := {}
  for ((name,f),value) in inputs do
    if (scalars.storage.lookup f).isSome then continue
    let formal ← liftM <| resolve f
    if let .var param := formal then
      if (scalars.storage.lookup param).isSome then continue
    let source := if formal matches .var _ then scalar else h
    if let some ty := source.declared (h.term value) then
      bindings ← liftM <| bind bindings f formal ty
    else p ← h.addPeer p value (formal,(name,f),value)
  let observe := fun (seen : Std.HashMap String String) (name : String) x =>
    (seen[name]?).elim (h.ordinary x) pure
  let valueType := fun x => h.toOperandContext.scalarValue (h.term x)
  -- First use declared and computed storage, then match omitted
  -- arguments, then apply defaults. A field can supply both kinds
  -- of evidence without a second query of its producer.
  for group in p.groups do
    let initial := bindings.storage
    for (formal,(name,f),x) in group do
      unless hasUnbound initial formal do continue
      let ty ← observe known name x
      if lexical then known := known.insert name ty
      let ty := if formal matches .var _ then valueType x ty else ty
      bindings ← liftM <| bind bindings f formal ty
    if lexical then
      for ((name,f),x) in inputs do
        let missing := c.shape.parameters.filter fun p => (bindings.storage.lookup p).isNone
        if missing.isEmpty then break
        if appliedParameter missing f then
          let ty ← (h.declared (h.term x)).elim (observe known name x) pure
          known := known.insert name ty
          bindings ← liftM <| c.matchField calls scope bindings f (valueType x ty)
      lexical := false
  liftM <| c.shape.parameters.mapM (m := Except String) fun p => do
    let some t := bindings.written.lookup p <|> bindings.storage.lookup p
      | throw s!"cannot infer '{p}' for '{c.spelling}'. Declare the result type or supply type arguments"
    return t

private def NamedConstructor.fieldCountError (c : NamedConstructor) (fields : List (String × String))
    (supplied : Nat) : String :=
  let name := match c.written?,c.tag with
    | some owner, some tag => owner ++ "." ++ tag
    | _,_ => c.spelling
  let unit := if fields.length == 1 then "field" else "fields"
  let missing := (fields[supplied]?.map fun f => s!". Missing '{f.1}'").getD ""
  s!"'{name}' expects {fields.length} {unit}, found {supplied}{missing}"

/-- Expand by declared field name before specializing the field types.
    Neither specialization nor inference evaluates a field or its index. -/
def NamedConstructor.prepare
    (c : NamedConstructor) (ty : String) (hints : OperandHints m α)
    (expand : List (String × String) → List (String × Int) → m (List α)) :
    m (String × List (α × String)) := do
  let fields ← liftM <| c.shape.fields c.spelling c.tag
  let defaults := c.shape.constructorDefaults
  let defaults := match c.tag with
    | none => defaults
    | some tag => defaults.filterMap fun (k,n) =>
      (k.dropPrefix? (tag ++ ".")).map fun field => (field.toString,n)
  let values ← expand fields defaults
  unless values.length == fields.length do
    liftM (.error (c.fieldCountError fields values.length) : Except String Unit)
  let (ty,args) ← if c.needsInference then do
    let args ← c.infer hints fields values
    pure (hints.calls.spelling (.named c.family args),args.map hints.calls.spelling)
    else pure (ty,c.args)
  let bindings ← liftM <| bindTypeArguments c.spelling c.shape.parameters args
  let fields ← liftM <| hints.shapes.fieldTypes c.shape ty bindings fields
  return (ty,values.zip (fields.map Prod.snd))

/-- Integer inputs fix their specialization before destinations.
    Other computed peers supply evidence only for open parameters. -/
def OperandHints.nestedHints
    (c : Callable) (args : List α) (results : List (Option String)) (complete := false) : m (Std.HashMap String String) := do
  let inputs := c.inputs.zip args
  let mut known := #[]
  let mut hints := {}
  for (f,x) in inputs do
    let some elem ← h.scalarInput? c f x | continue
    hints := hints.insert f.name elem
  if let [(f,x)] := inputs then
    if !hints.isEmpty || results.all Option.isNone || !c.needsContext f (h.term x) then return hints
  let typed := if hints.isEmpty then h else h.valuePeers
  for (param,peers) in h.calls.peerGroups c c.typeParams inputs do
    let some (first,_) := peers.head? | continue
    let width ← typed.scalarInputs c param inputs peers hints
    let some (selected,promoted) := width.promotion | continue
    known := known.push (first,selected)
    if h.calls.erasesArguments then
      for ((f,x),t) in width.observed do
        if computedInput (h.term x) && h.calls.hasArguments t then
          hints := hints.insert f.name t
    for (f,_) in promoted do hints := hints.insert f.name selected
  if known.size == c.typeParams.length then return hints
  unless inputs.any (fun (f,x) => c.needsContext f (h.term x) && (c.inputHint f).isNone) do return hints
  for (f,x) in inputs do
    if let some ty := hints[f.name]? <|> h.declared (h.term x) then known := known.push (f,ty)
    else if (h.term x matches .window .. | .unary {text := "edit", ..} (.window ..)) &&
        f.type.any (appliedParameter c.typeParams) then
      known := known.push (f, ← h.ordinary x)
  for (f,ty?) in c.successResults.zip results do
    if let some ty := ty? then known := known.push (f,ty)
  -- A lone input without a destination has no peer.
  if known.isEmpty && (inputs matches [_]) then return hints
  let mut resolved := c
  unless known.isEmpty do
    let .ok instance_ := h.calls.inferStorage c known complete | return hints
    resolved := instance_
  unless resolved.typeParams.isEmpty do
    let mut p := {}
    for (f,x) in inputs do p ← h.addPeer p x (f,x)
    let contextual := p.defaults
    let wanted := resolved.typeParams.filter fun param =>
      contextual.any fun (f,_) => f.type.any (needsTypeArgument [param])
    unless wanted.isEmpty do
      let supplied := fun (xs : Array (Source.Formal × α)) => xs.filterMapM fun (f,x) => do
        if f.type.any (needsTypeArgument wanted) && (h.declared (h.term x)).isNone then
          return some (f, ← h.ordinary x)
        return none
      let typed ← supplied p.typed
      let defaults ← supplied (p.floats ++ p.signed)
      let .ok instance_ := h.calls.inferStorage c (known ++ typed) complete defaults | return hints
      resolved := instance_
  for (f,x) in resolved.inputs.zip args do
    if !hints.contains f.name && resolved.needsContext f (h.term x) then
      if let some ty := resolved.inputType? h.calls h.shapes (h.term x) f (resolved.inputHint f) then
        hints := hints.insert f.name ty
  return hints

/-- The typed peers of a single open result can supply its width. -/
private def Callables.resultPeers? (s : Callables) (c : Callable)
    (inputs : List (Source.Formal × α)) : Option (String × List (Source.Formal × α)) := do
  let [out] := c.successResults | none
  let some (.var param) := out.type.bind (s.formalType? c) | none
  let group ← (s.peerGroups c [param] inputs).head?
  guard !group.2.isEmpty
  return group

/-- A choice allocates the common result slot before either call.
    Core derives a reference's lenders from the actual inputs.
    A scoped product must already name the caller's view slots. -/
@[inline] private def OperandHints.resultHint? (place : String → String) (c : Callable)
    (inputs : m (List (Source.Formal × α))) : m (Option String) := do
  let [out] := c.successResults | return none
  let some ty := out.type <|> c.frame.resultType out.name | return none
  unless ty.contains '@' do return some ty
  if let some kind := h.calls.storageType? ty then
    if kind matches .ref _ then return some (unanchored ty)
    if kind.isLoan then return some ty
  let actuals ← inputs
  return some (reanchor ty fun name => Id.run do
    let some (_,x) := actuals.find? (fun (f,_) => f.name == name) | return name
    let input := match h.term x with
      | .unary {text := "edit", ..} arg => arg
      | arg => arg
    let some root := storagePlace? input | return name
    return place root.text)

/-- Inspect a producer's result before evaluating its operands.
    Contextual literals can take their type from a later operand. -/
def OperandHints.producedType? (place : String → String) (c : Callable) (arguments : m (List α)) : m (Option String) := do
  unless c.typeParams.isEmpty do
    let inputs := c.inputs.zip (← arguments)
    let mut known : Std.HashMap String String := {}
    if let some (param,peers) := h.calls.resultPeers? c inputs then
      let h := if peers.all (fun (f,_) => c.mode f matches .read | .value) then h.valuePeers else h
      let matched := inputs.any fun (f,_) => f.type.any (appliedParameter [param])
      if peers matches _ :: _ :: _ then
        let width ← h.scalarInputs c param inputs peers
        if !matched then
          if let some (t,_) := width.promotion then return some t
        known := width.record (·.1.name)
      -- A matching argument may retain a different spelling of the
      -- same storage. Consult the worker's matcher after promotion.
      unless matched do
        let typed := h.withTypes fun (f : Source.Formal) => known[f.name]?
        if let first :: rest ← typed.peerTypes peers then
          let first := unanchored first
          for next in rest do
            unless h.calls.inlineResult first (unanchored next) do
              let name := h.calls.nominals.visible
              liftM (.error s!"'{param}' matches both '{name first}' and '{name next}'. Supply a type argument." : Except String Unit)
          if c.declaredBounds.contains (.floating,param) && !h.calls.hasArguments first then
            if let some t := rest.find? h.calls.hasArguments then return some (unanchored t)
          return some first
    let mut p := {}
    for (f,x) in inputs do
      let source := if (h.calls.readType? c f).any scalarRead then h.valuePeers else h
      let ty ← (known[f.name]?).elim (source.ordinary x) pure
      p ← h.addPeer p x (f,ty)
    let .ok instance_ := h.calls.inferExpression c p.typed none (defaults := p.defaults) | return none
    return ← h.resultHint? place instance_ (pure inputs)
  h.resultHint? place c (do return c.inputs.zip (← arguments))

end Vive.Surface.Frame
