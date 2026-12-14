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

/-- Preserve the written referent. An alias may contain type
    arguments that determine a subsequent specialization. -/
private def OperandContext.scalarLoan? (ty : String) : Option String := do
  guard (ty.back == '>' || !h.shapes.isScalar ty)
  if let some s := h.shapes.lookup? (Text.before ty '<') then
    guard (s.layout matches .reference _ | .atom (.var _))
  let ("ref",[value]) ← (h.shapes.application (unanchored ty)).toOption | none
  guard (h.shapes.isScalar value)
  return value

/-- A matching application supplies arguments that storage may omit.
    Open the aggregate before giving up on an unmatched constructor. -/
private def Callables.writtenArguments (s : Callables) (params : List String) (decl actual : String) :
    Except String Core.TypeBindings.Env := do
  let ty := unanchored decl
  let f ← Core.parseTy params ty
  let a ← Core.parseTy s.parameters (unanchored actual)
  let collect := fun (formal supplied : Core.Ty) =>
    (Core.TypeBindings.collect [] formal.referent supplied.referent).toOption.getD []
  let known := collect f a
  unless hasUnbound known f do return known
  let some aliases := s.aliasScope | return known
  let scope ← aliases.get
  let some (f,a) := aliases.inputs? scope f f a | return known
  return known ++ collect f a

private def Callables.readsScalar (s : Callables) (c : Callable) (f : Source.Formal) :=
  (c.mode f matches .read | .value) &&
    (f.type.bind (s.formalType? c)).any (fun ty => ty.isScalar || (ty matches .var _))

private def NamedConstructor.spelling (c : NamedConstructor) :=
  (c.written? <|> c.tag).getD ".(...)"

private def Callables.hasArguments (s : Callables) (ty : String) :=
  ty.back == '>' || s.aliasScope.any (·.projected.get.contains ty)

/-- Storage keeps the selected integer width. Other peer groups
    consult places before computed values. An aggregate also retains
    written arguments for an otherwise identical scalar. -/
private def OperandContext.spellings (inputs : Array (Expr × String × α)) (stored := true) : List α := Id.run do
  let rows := inputs.toList
  let types := fun (xs : List (Expr × String × α)) => xs.map (·.2.2)
  if inputs.size ≤ 1 then return types rows
  let (places,computed) := rows.partition fun (e,t,_) =>
    h.shapes.isInteger t || (h.declared e).isSome
  let fields := fun (xs : List (Expr × String × α)) =>
    if stored then
      let (written,plain) := xs.partition fun (_,t,_) => h.shapes.isInteger t || h.calls.hasArguments t
      types written ++ types plain
    else types xs
  return fields places ++ fields computed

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
    let some a ← h.aliasInput? x | return none
    let some b ← h.aliasInput? y | return none
    let a := (h.scalarLoan? a).getD a
    let b := (h.scalarLoan? b).getD b
    return some (h.shapes.choiceType h.calls.storageType? x y a b)
  | .call {text := "[]", ..} ⟨args⟩ => do
    let mut rows := #[]
    for x in args.attach do
      let some raw ← h.aliasInput? x.val | continue
      let t := (h.scalarLoan? raw).getD raw
      rows := rows.push (x.val,t,t)
    let some ty := (h.spellings rows).head? | return none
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
        rows := rows.push (e,t,visible)
        hidden := hidden ++ omitted
      let bound := (h.spellings rows).flatten ++ hidden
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
      let actual := if h.calls.readsScalar c f then (h.scalarLoan? actual).getD actual else actual
      provided := provided.push (e,actual,(f,actual))
    let inputs := if c.inputs.any (fun f => f.type.any (appliedParameter c.typeParams))
      then provided.map (·.2.2) else (h.spellings provided false).toArray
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
    if (IntegerOp.shift? op.text).isSome then return ← h.evidence x
    unless commonArithmetic op.text do return .typed
    let left ← h.evidence x
    if left matches .typed then return .typed
    return left.join (← h.evidence y)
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

/-- Compound arguments carry the receiving precision in a slot.
    A procedure call accepts the result hint directly. -/
@[inline] def OperandContext.floatSlot (e : Expr) : m Bool := do
  if (decimalAtom? e).isSome || contextualFloat e then return true
  if resultCall e then return false
  h.contextualCall e

/-- A receiver cannot retype arithmetic with a typed data operand.
    Check the last name before traversing the chain. A shift count supplies no width. -/
private def takesPrecision : Expr → Bool
  | .binary op x (.name t) => (t.isBase10 || (IntegerOp.shift? op.text).isSome) && first x
  | e => first e
where
  first : Expr → Bool
    | .unary _ x | .binary _ x _ | .propagate _ x => first x
    | .name t => t.isBase10
    | .literal .. | .call .. => true
    | _ => false

/-- A call may spell the literal default with an applied alias such as Same<word>. -/
private def OperandContext.defaultInteger (ty : String) :=
  ty == "word" || ty == "i64" || (ty.back == '>' &&
    (h.shapes.scalar? ty).any fun t => t == .word || t == .integer (.structural (.full ⟨true,.u64⟩)))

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
    if let some ty ← h.integerContext? a b x y then return ty
    if extremum op then return (h.shapes.selectionType? a b x y).getD "word"
  if op == "^" && h.shapes.boolean x && h.shapes.boolean y then return "bool"
  return h.shapes.operandType a b x y (mixed && commonArithmetic op)

/-- A bare name supplies its scalar value. For a reference result,
    Core checks the lenders at the call site. A callee's parameter
    names cannot name lenders in the local declaration. -/
def OperandContext.boundType (e : Expr) (ty : String) :=
  if e matches .name _ then (h.scalarLoan? ty).getD ty
  else if ty.contains '@' && (h.calls.storageType? ty matches some (.ref _)) then unanchored ty
  else ty

private def OperandContext.scalarValue (e : Expr) (ty : String) :=
  if e matches .unary .. then ty else (h.scalarLoan? ty).getD ty

private def bindingArm (a b : Expr) := if a matches .name _ then a else b

/-- A named arm already supplies its scalar value. Explicit loans
    and choices that can keep a loan need a numeric receiver. -/
def needsNumberSlot : Expr → Bool
  | .unary {text := "&", ..} (.name _) => true
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => !(bindingArm a b matches .name _)
  | _ => false

def OperandContext.choiceType (a b : Expr) (x y : String) : m String := do
  if x == y then return h.boundType (bindingArm a b) x
  let left := h.scalarLoan? x
  let right := h.scalarLoan? y
  if let (some l, some r) := (left, right) then
    if !(bindingArm a b matches .name _) && h.calls.inlineResult l r then return x
  let x := left.getD x
  let y := right.getD y
  if x != y then
    if let some ty ← h.integerContext? a b x y then return ty
  return h.shapes.choiceType h.calls.storageType? a b x y

end

private structure Peers (α : Type) where
  typed : Array α := #[]
  floats : Array α := #[]
  signed : Array α := #[]
  literals : Array α := #[]

private def Peers.groups (p : Peers α) := [p.typed,p.floats,p.signed,p.literals]

private def Peers.defaults (p : Peers α) := p.floats ++ p.signed ++ p.literals

private def Peers.computed (p : Peers α) := p.typed ++ p.floats ++ p.signed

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

/-- Typed values determine the specialization before the destination can
    constrain a literal. Check each input against the selected type,
    since two restricted ranges may share a wider third peer. -/
@[specialize] private def Callables.integerPeers
    (s : Callables) (shapes : RecordShapes) (param : String) (peers : List β)
    (typeOf : β → m (Option String)) : m (PeerWidth β) := do
  let mut selected := none
  let mut types := []
  let mut hints := []
  for peer in peers do
    let some ty ← typeOf peer | hints := peer :: hints; continue
    types := (peer,ty) :: types
    if some ty == selected then continue
    unless shapes.isInteger ty do return { observed := types }
    if selected.all (fun a => (shapes.widening? a ty).isSome) then selected := some ty
  let some t := selected | return {}
  for (peer,ty) in types do
    if ty == t then continue
    match shapes.integerFit (some ty) (some t) with
    | .identity => pure ()
    | .wider _ => hints := peer :: hints
    | .checked =>
      let name := s.nominals.visible
      liftM (.error s!"'{param}' matches both '{name t}' and '{name ty}'. Convert the operands to one integer type." : Except String Unit)
  return ⟨some (t,hints), types⟩

private def OperandHints.integerPeers (param : String) (peers : List β) (operand : β → α) : m (PeerWidth β) :=
  h.calls.integerPeers h.shapes param peers fun peer => do
    let x := operand peer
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
    if let some (t,promoted) := (← s.integerPeers shapes p peers (fun (_,ty) => pure ty.join)).promotion then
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

/-- Inspect a producer when a shared result can supply the input or
    when the formal's scalar representation erases type arguments. -/
private def OperandHints.scalarInput? (c : Callable) (f : Source.Formal) (x : α) : m (Option String) := do
  let e := h.term x
  if e matches .unary .. then return none
  if let some ty := h.declared e then return h.toOperandContext.scalarLoan? ty
  let applied := (e matches .call .. | .propagate .. | .field .. | .index ..) && f.type.any fun spelling =>
    spelling.back == '>' && (h.calls.formalType? c spelling).any Core.Ty.isScalar
  unless applied do
    unless ← h.toOperandContext.lendsResult e do return none
  let ty ← h.ordinary x
  if applied && h.calls.hasArguments ty && h.shapes.isScalar ty then return some ty
  return h.toOperandContext.scalarLoan? ty

private def OperandHints.integerInputs (c : Callable) (param : String) (peers : List (Source.Formal × α)) :
    m (PeerWidth (Source.Formal × α)) :=
  if !c.declaredBounds.contains (.floating,param) && peers.all (fun (f,_) => c.mode f matches .read | .value) then
    h.integerPeers param peers Prod.snd
  else pure {}

/-- Inferred fields and array elements have no destination. An all-literal
    integer row defaults to i64 if a value is signed, or word otherwise. -/
private def OperandHints.integerRow (param : String) (peers : List β) (operand : β → α) :
    m (PeerWidth β) := do
  let _ :: _ :: _ := peers | return {}
  let literals? := peers.foldlM (fun signed x => (literalSign? (h.term (operand x))).map (· || signed)) false
  if let some signed := literals? then return {promotion := some (if signed then "i64" else "word", [])}
  h.integerPeers param peers operand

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
  let width ← h.integerRow "array element" entries Prod.snd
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
  for (p,t) in (Core.TypeBindings.collect [] f a).toOption.getD [] do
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

/-- Infer integer fields as for a generic call. Other parameters first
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
  let mut lexical := fields.any (fun p => p.2.back == '>') &&
    calls.aliasScope.any (fun aliases => !aliases.erasing.get.isEmpty)
  let mut integers : FieldTypes := {}
  let mut known : Std.HashMap String String := {}
  if inputs matches _ :: _ :: _ then
    for (param,peers) in barePeers c.shape.parameters inputs (fun pair => some pair.1.2) (fun f => (resolve f).toOption) do
      if lexical && peers.all (fun x => (literalSign? (h.term x.2)).isSome) then continue
      let width ← scalar.integerRow param peers Prod.snd
      if let some (t,_) := width.promotion then
        let decl := if !lexical then param else
          width.observed.foldl (fun d ((f,_),ty) => if ty == t then f.2 else d) param
        integers ← liftM <| bind integers decl (.var param) t
      else known := width.record (·.1.1) known
  let mut bindings := integers
  let mut p := {}
  for ((name,f),value) in inputs do
    if (integers.storage.lookup f).isSome then continue
    let formal ← liftM <| resolve f
    if let .var param := formal then
      if (integers.storage.lookup param).isSome then continue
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
@[inline] def NamedConstructor.prepare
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
    unless h.calls.readsScalar c f do continue
    hints := hints.insert f.name elem
  if let [(f,x)] := inputs then
    if !hints.isEmpty || results.all Option.isNone || !c.needsContext h.shapes f (h.term x) then return hints
  let typed := if hints.isEmpty then h else h.valuePeers
  for (param,peers) in h.calls.peerGroups c c.typeParams inputs do
    let some (first,_) := peers.head? | continue
    if let some (t,promoted) := (← typed.integerInputs c param peers).promotion then
      known := known.push (first,t)
      for (f,_) in promoted do hints := hints.insert f.name t
  if known.size == c.typeParams.length then return hints
  unless inputs.any (fun (f,x) => c.needsContext h.shapes f (h.term x) && (c.inputHint f).isNone) do return hints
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
      for (f,x) in p.computed do
        if f.type.any (needsTypeArgument wanted) && (h.declared (h.term x)).isNone then
          known := known.push (f, ← h.ordinary x)
      let .ok instance_ := h.calls.inferStorage c known complete | return hints
      resolved := instance_
  for (f,x) in resolved.inputs.zip args do
    if !hints.contains f.name && resolved.needsContext h.shapes f (h.term x) then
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
    A scoped product's type must already name the caller's view slots. -/
@[inline] private def OperandHints.resultHint? (place : String → String) (c : Callable)
    (inputs : m (List (Source.Formal × α))) : m (Option String) := do
  let [out] := c.successResults | return none
  let some ty := out.type <|> c.frame.resultType out.name | return none
  unless ty.contains '@' && !(h.calls.storageType? ty).any Core.Ty.isLoan do return some ty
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
        let width ← h.integerInputs c param peers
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
          return some first
    let mut p := {}
    for (f,x) in inputs do
      let source := if h.calls.readsScalar c f then h.valuePeers else h
      let ty ← (known[f.name]?).elim (source.ordinary x) pure
      p ← h.addPeer p x (f,ty)
    let .ok instance_ := h.calls.inferExpression c p.typed none (defaults := p.defaults) | return none
    return ← h.resultHint? place instance_ (pure inputs)
  h.resultHint? place c (do return c.inputs.zip (← arguments))

end Vive.Surface.Frame
