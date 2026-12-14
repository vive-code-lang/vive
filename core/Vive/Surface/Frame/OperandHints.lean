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

/-- Bind forwarded and named inputs while keeping the position of each
    explicit operand. Group members and defaults have no written position. -/
private def writtenInputs? (groups : Source.InputGroups) (roles : Option Source.LogicalCall)
    (slots : List α) (name : α → String) (args : List Expr) : Option (List (Option Nat)) := do
  let indexed := args.zipIdx.map fun (e, i) => (e, some i)
  let indexed ← (groupArguments groups roles indexed slots Prod.fst (fun x e => (e, x.2))
    (fun e _ => (e, none)) name (fun _ _ => "")).toOption
  let named := fun (x : Expr × Option Nat) => (namedArgument? x.1).map fun (t,_) => (t, x.2)
  let positional := indexed.filter fun x => (named x).isNone
  let (front, range?, missing, tail) ← match alignArguments positional slots (fun x => (operandRange? x.1).isSome) with
    | .invalid => none
    | .direct => some (positional, none, slots.drop positional.length, [])
    | .gap head gap middle last => some (head, gap.2, middle, last)
  let names := inputLabels roles
  let middle ← selectOverrides (fun f => inputLabel names (name f))
    (fun _ _ => some range?) (fun _ => none) missing (indexed.filterMap named) #[]
  return front.map Prod.snd ++ middle.toList ++ tail.map Prod.snd

private def writtenOperands? (groups : Source.InputGroups) (roles : Option Source.LogicalCall)
    (fields : List α) (name : α → String) (args : List Expr) : Option (List (α × {e // e ∈ args})) := do
  unless args.any rangeArgument do return fields.zip args.attach
  let positions ← writtenInputs? groups roles fields name args
  let indexed := args.attach.toArray
  return (fields.zip positions).filterMap fun (f,i) => do
    let n ← i
    return (f, ← indexed[n]?)

private inductive ResultInput where
  | storage | lexical (params : List String) (decl : String) | unrelated

private def appliedParameter (params : List String) (spelling : String) :=
  let ty := unanchored spelling
  ty.back == '>' && needsTypeArgument params ty

/-- Classify inputs sharing a result parameter. A transparent alias can
    mention a parameter that its storage omits. An empty row selects all. -/
private def Callables.resultInputs? (s : Callables) (groups : Source.InputGroups)
    (c : Callable) (args : List Expr) : Option (List ResultInput) := do
  guard !c.typeParams.isEmpty
  let [out] := c.successResults | none
  let ty ← out.type.bind (s.formalType? c)
  let params := (Core.TypeGrowth.variables ty).map Prod.fst
  guard !params.isEmpty
  let slots := c.inputs
  let role := fun (f : Source.Formal) =>
    if f.type == out.type || (f.type.bind (s.formalType? c)).any
        (fun t => (Core.TypeGrowth.variables t).any fun (p,_) => params.contains p) then ResultInput.storage
    else match f.type with
      | some t => if appliedParameter params t then .lexical params t else .unrelated
      | none => .unrelated
  if !args.any rangeArgument then
    return if slots.all (·.type == out.type) then [] else slots.map role
  let written ← writtenInputs? groups c.frame.logical slots (·.name) args
  let mut mask := Array.replicate args.length ResultInput.unrelated
  for (f,i?) in slots.zip written do
    let r := role f
    if r matches .unrelated then continue
    let i ← i?
    unless mask[i]? matches some .storage do mask := mask.set! i r
  return mask.toList

private def Evidence.join : Evidence → Evidence → Evidence
  | .typed, _ | _, .typed => .typed
  | .floating, _ | _, .floating => .floating
  | .digits a x, .digits b y => .digits (a || b) (x || y)

section
variable {m : Type → Type} [Monad m]

/-- Preserve the written referent. An alias may contain type
    arguments that determine a subsequent specialization. -/
private def OperandContext.scalarLoan? (h : OperandContext m) (ty : String) : Option String := do
  guard (!h.shapes.isScalar ty)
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
  unless f.anyTerm (fun | .var p => (known.lookup p).isNone | _ => false) do return known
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

/-- A forwarded operand names the receiving slot or one of its
    fields. A written label wraps the value but never changes its type. -/
private def OperandContext.spelledInput? (h : OperandContext m) (e : Expr)
    (name : String) (roles : Option Source.LogicalCall) (query : m (Option String)) :
    m (Option (Expr × String)) := do
  let label := fun (n : Token) => {n with text := inputLabel (inputLabels roles) name}
  let place := match e with
    | .name n => if n.text == ".." then some (Expr.name (label n)) else none
    | .field b n => if n.text == ".." then some (.field b (label n)) else none
    | _ => none
  if let some p := place then return (h.declared p).map (p,·)
  let term := ((namedArgument? e).map Prod.snd).getD e
  return (← query).map (term,·)

/-- Storage keeps the selected integer width. Other peer groups
    consult places before computed values. An aggregate also retains
    written arguments for an otherwise identical scalar. -/
private def OperandContext.spellings (h : OperandContext m)
    (inputs : Array (Expr × String × α)) (stored := true) : List α := Id.run do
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
private def OperandContext.lexicalCallee? (h : OperandContext m) (t : Token)
    (args : List Expr) : m (Option (Callable × Option (Expr × String))) := do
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
    return (← lookup target,some (e,ty))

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
      for ((name,field),x) in slots do
        unless needsTypeArgument ps field do continue
        let some (e,raw) ← h.spelledInput? x.val name none (h.aliasInput? x.val) | continue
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
    if c.typeParams.isEmpty || (h.calls.formalType? c ty).all
        (fun f => (Core.TypeGrowth.variables f).isEmpty) then return some ty
    let formals := if receiver.isSome then c.inputs.tail else c.inputs
    let some slots := writtenOperands? h.groups c.frame.logical formals (·.name) args | return none
    let mut provided := #[]
    if let some (place,ty) := receiver then
      let some f := c.inputs.head? | return none
      let actual := if h.calls.readsScalar c f then (h.scalarLoan? ty).getD ty else ty
      provided := provided.push (place,actual,(f,actual))
    for (f,x) in slots do
      unless f.type.any (needsTypeArgument c.typeParams) do continue
      let some (e,actual) ← h.spelledInput? x.val f.name c.frame.logical (h.aliasInput? x.val) | continue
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

private def OperandContext.erasedInput (h : OperandContext m) (params : List String)
    (decl : String) (e : Expr) : m Evidence := do
  let some raw ← h.aliasInput? e | return .digits false true
  let raw := unanchored raw
  unless h.calls.hasArguments raw do return .digits false false
  let .ok known := h.calls.writtenArguments params decl ((h.scalarLoan? raw).getD raw) | return .digits false true
  if params.all (fun p => (known.lookup p).isSome) then return .typed
  return .digits false true

/-- Start with the implicit receiver's evidence. The rest of the row
    corresponds to the written expressions in order. -/
private def OperandContext.resultRoles? (h : OperandContext m) (t : Token)
    (args : List Expr) : m (Option (List ResultInput × Evidence)) := do
  let neutral := Evidence.digits false false
  if t.floatIntrinsic?.isSome then return some ([],.floating)
  if t.text == "[]" then return some ([],neutral)
  let some (c,receiver) ← h.lexicalCallee? t args | return none
  let written := receiver.elim args fun (e,_) => e :: args
  -- An implementation fixes its associated result even when none
  -- of the written input types mention that parameter.
  if c.frame.member.isSome && (← h.aliasInput? (.call t ⟨args⟩)).isSome then return none
  let some roles := h.calls.resultInputs? h.groups c written | return none
  let some (e,_) := receiver | return some (roles,neutral)
  let k ← match roles.headD .storage with
    | .storage => pure Evidence.typed
    | .lexical ps decl => h.erasedInput ps decl e
    | .unrelated => pure neutral
  return some (roles.tail,k)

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
    let some (roles,initial) ← h.resultRoles? t args | return .typed
    if initial matches .typed then return initial
    if roles.isEmpty && args.any (fun x => (h.declared x).isSome) then return .typed
    let mut peers := roles
    let mut k := initial
    for x in args.attach do
      let role := peers.headD .storage
      peers := peers.tail
      let next ← match role with
        | .storage => h.evidence x.val
        | .lexical params decl => h.erasedInput params decl x.val
        | .unrelated => pure (.digits false false)
      k := k.join next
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
private def OperandContext.callEvidence (h : OperandContext m)
    (e : Expr) : m Evidence := do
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
private def Evidence.atWidth (k : Evidence) (ty : String) : Evidence :=
  if (k matches .digits _ true) && k.width != ty then .typed else k

@[inline] def OperandContext.contextualCall (h : OperandContext m) (e : Expr) : m Bool := do
  return (← h.callEvidence e).floatContext e

/-- Compound arguments carry the receiving precision in a slot.
    A procedure call accepts the result hint directly. -/
@[inline] def OperandContext.floatSlot (h : OperandContext m) (e : Expr) : m Bool := do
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

private def defaultInteger (ty : String) := ty == "word" || ty == "i64"

def OperandContext.untypedInteger (h : OperandContext m) (e : Expr) (ty : Option String := none) : m Bool := do
  unless takesPrecision e do return false
  if contextualInteger e then return true
  let k ← h.callEvidence e
  return (ty.elim k k.atWidth).integer

def OperandContext.booleanType? (h : OperandContext m)
    (other : Expr) (peer : m String) (target : m (Option String)) : m (Option String) := do
  if let some sign := literalSign? other then
    return (← target) <|> if sign then some "i64" else none
  if booleanSyntax other then return ← target
  let ty ← peer
  if ty == "bool" then return ← target
  if takesPrecision other && defaultInteger ty then
    if ((← h.callEvidence other).atWidth ty).integer then return (← target) <|> some ty
  return some ty

private def OperandContext.integerWidth? (h : OperandContext m) (k : Evidence)
    (other : Expr) (peer : String) (target : Option String) : m (Option String) := do
  if h.shapes.boolean peer then
    return target.filter h.shapes.isInteger <|> some k.width
  unless h.shapes.isInteger peer do return none
  if !takesPrecision other || !defaultInteger peer then return some peer
  let otherKind := (← h.evidence other).atWidth peer
  if otherKind matches .typed then return some peer
  return target.filter h.shapes.isInteger <|> some (k.join otherKind).width

/-- A fixed integer operand wins over the receiver. A decimal can use
    the receiver's precision while pure integer arithmetic keeps its domain. -/
def OperandContext.peerType? (h : OperandContext m) (e other : Expr)
    (own peer : m String) (target : m (Option String)) : m (Option String) := do
  unless takesPrecision e do return none
  let k ← h.callEvidence e
  if k matches .digits _ true then
    let ty ← own
    if k.width != ty && h.shapes.isInteger ty then return none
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
    if defaultInteger ty then
      if let some dst ← target then
        if ← h.untypedInteger other (some ty) then return (some dst).filter h.shapes.fixedInteger
    return (some ty).filter h.shapes.fixedInteger
  return none

private def OperandContext.integerContext? (h : OperandContext m)
    (a b : Expr) (x y : String) (target : Option String := none) : m (Option String) := do
  for (e, other, ty, peer) in [(a,b,x,y), (b,a,y,x)] do
    if takesPrecision e && defaultInteger ty then
      let k := (← h.callEvidence e).atWidth ty
      if k.integer then return ← h.integerWidth? k other peer target
  return none

def OperandContext.selection? (h : OperandContext m)
    (a b : Expr) (left right : m String) (target : Option String := none) : m (Option String) := do
  if let some ty := target.bind h.shapes.floatName? then return some ty
  let x ← left
  let y ← right
  if let some ty ← h.integerContext? a b x y target then return (some ty).filter h.shapes.fixedInteger
  return h.shapes.selectionType? a b x y target

@[inline] def OperandContext.binaryType (h : OperandContext m)
    (op : String) (a b : Expr) (x y : String) : m String := do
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
def OperandContext.boundType (h : OperandContext m) (e : Expr) (ty : String) :=
  if e matches .name _ then (h.scalarLoan? ty).getD ty
  else if ty.contains '@' && (h.calls.storageType? ty matches some (.ref _)) then unanchored ty
  else ty

private def bindingArm (a b : Expr) := if a matches .name _ then a else b

/-- A named arm already supplies its scalar value. Explicit loans
    and choices that can keep a loan need a numeric receiver. -/
def needsNumberSlot : Expr → Bool
  | .unary {text := "&", ..} (.name _) => true
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => !(bindingArm a b matches .name _)
  | _ => false

def OperandContext.choiceType (h : OperandContext m)
    (a b : Expr) (x y : String) : m String := do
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

private def OperandHints.addPeer {m : Type → Type} [Monad m] (h : OperandHints m α)
    (p : Peers β) (x : α) (v : β) : m (Peers β) := do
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

/-- Typed values determine the specialization before the destination can
    constrain a literal. Check each input against the selected type,
    since two restricted ranges may share a wider third peer. -/
@[specialize] private def Callables.integerPeer? {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (s : Callables) (shapes : RecordShapes) (param : String) (peers : List β)
    (typeOf : β → m (Option String)) : m (Option (String × List β)) := do
  let mut selected := none
  let mut types := []
  let mut hints := []
  for peer in peers do
    let some ty ← typeOf peer | hints := peer :: hints; continue
    types := (peer,ty) :: types
    if some ty == selected then continue
    unless shapes.isInteger ty do return none
    if selected.all (fun a => (shapes.widening? a ty).isSome) then selected := some ty
  let some t := selected | return none
  for (peer,ty) in types do
    if ty == t then continue
    match shapes.integerFit (some ty) (some t) with
    | .identity => pure ()
    | .wider _ => hints := peer :: hints
    | .checked =>
      let name := s.nominals.visible
      liftM (.error s!"'{param}' matches both '{name t}' and '{name ty}'. Convert the operands to one integer type." : Except String Unit)
  return some (t,hints)

private def OperandHints.integerPeer? {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (h : OperandHints m α) (param : String) (bounded : Bool)
    (peers : List β) (operand : β → α) : m (Option (String × List β)) :=
  h.calls.integerPeer? h.shapes param peers fun peer => do
    let x := operand peer
    if let some t := h.declared (h.term x) then return some t
    let e := h.term x
    -- Unconstrained integers default to word or i64.
    let ty? ← if bounded && !contextualInteger e then some <$> h.ordinary x else pure none
    if ty?.all (fun ty => ty == "word" || ty == "i64") then
      unless (← h.toOperandContext.evidence e) matches .typed do return none
    return some (← ty?.elim (h.ordinary x) pure)

/-- A handler's implicit roles constrain inference even when the
    caller supplies only the trailing places. -/
def Callables.slotHints {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (s : Callables) (c : Callable) (shapes : RecordShapes) (row : List (Source.Field × String))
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
    if let some (t,promoted) ← s.integerPeer? shapes p peers (fun (_,ty) => pure ty.join) then
      for (f,_) in promoted do hints := hints.insert f.name t
  return hints

def Callable.widenInputs {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (c : Callable) (calls : Callables) (shapes : RecordShapes)
    (entry : List Source.Field) (args : List String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m (List String) := do
  unless entry.length == args.length do return args
  let row := entry.zip args
  let hints ← calls.slotHints c shapes row typeOf
  row.mapM fun
    | (.slot f,x) => c.widenInput shapes hints f x typeOf promote
    | (_,x) => pure x

private def OperandHints.valuePeers {m : Type → Type} [Monad m] (h : OperandHints m α) : OperandHints m α :=
  let value := fun (e : Expr) ty =>
    if e matches .unary .. then ty else (h.toOperandContext.scalarLoan? ty).getD ty
  {h with
    declared := fun e => (h.declared e).map (value e)
    ordinary := fun x => value (h.term x) <$> h.ordinary x}

private def OperandContext.lendsResult {m : Type → Type} [Monad m] (h : OperandContext m) :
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
private def OperandHints.scalarInput? {m : Type → Type} [Monad m] (h : OperandHints m α)
    (c : Callable) (f : Source.Formal) (x : α) : m (Option String) := do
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

private def OperandHints.integerInputs? {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (h : OperandHints m α) (c : Callable) (param : String) (peers : List (Source.Formal × α)) :
    m (Option (String × List (Source.Formal × α))) :=
  if peers.all (fun (f,_) => c.mode f matches .read | .value) then
    h.integerPeer? param (c.declaredBounds.contains (.integer,param)) peers Prod.snd
  else pure none

/-- Inferred fields and array elements have no destination. An all-literal
    integer row defaults to i64 if a value is signed, or word otherwise. -/
private def OperandHints.integerRow? {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (h : OperandHints m α) (param : String) (peers : List β) (operand : β → α) :
    m (Option String) := do
  let _ :: _ :: _ := peers | return none
  let literals? := peers.foldlM (fun signed x => (literalSign? (h.term (operand x))).map (· || signed)) false
  if let some signed := literals? then return some (if signed then "i64" else "word")
  return (← h.integerPeer? param false peers operand).map Prod.fst

private def OperandHints.peerTypes {m : Type → Type} [Monad m]
    (h : OperandHints m α) (values : List α) : m (List String) := do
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
def OperandHints.arrayType {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (h : OperandHints m α) (values : List α) : m String := do
  let h := h.valuePeers
  let types ← (← h.integerRow? "array element" values id).elim (h.peerTypes values) fun ty => pure [ty]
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
    (types : FieldTypes) (formal : Core.Ty) (ty : String) : Except String FieldTypes := do
  let actual ← scope.resolve calls.parameters (unanchored ty)
  let storage ← Core.Check.inferCallBinding c.spelling types.storage formal actual
  let selected := {types with storage}
  unless formal.anyTerm (fun | .var p => (types.written.lookup p).isNone | _ => false) do return selected
  let some raw := calls.writtenValue? ty actual | return selected
  if let .var p := formal then return ⟨storage,(p,raw) :: types.written⟩
  let some aliases := calls.aliasScope | return selected
  let some (f,a) := aliases.inputs? scope formal formal raw | return selected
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
    if (found.storage.lookup p).isNone then found ← c.bindField calls scope found (.var p) (calls.spelling t)
  return found

/-- Infer integer fields as for a generic call. Other parameters first
    match declared places structurally, then computed fields. -/
private def NamedConstructor.infer {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (c : NamedConstructor) (h : OperandHints m α) (fields : List (String × String))
    (values : List α) : m (List Core.Ty) := do
  let calls := h.calls
  let scope ← liftM <| calls.aliasScope.elim (pure {}) (·.get)
  let bind := c.bindField calls scope
  let inputs := fields.zip values
  let resolve := fun (f : String) => scope.resolve c.shape.parameters (unanchored f)
  let scalar := h.valuePeers
  let lexical := fields.any (fun p => p.2.back == '>') &&
    calls.aliasScope.any (fun aliases => !aliases.erasing.get.isEmpty)
  let mut integers : FieldTypes := {}
  if inputs matches _ :: _ :: _ then
    for (param,peers) in barePeers c.shape.parameters inputs (fun pair => some pair.1.2) (fun f => (resolve f).toOption) do
      if lexical && peers.all (fun x => (literalSign? (h.term x.2)).isSome) then continue
      if let some t ← scalar.integerRow? param peers Prod.snd then
        integers ← liftM <| bind integers (.var param) t
  let mut bindings := integers
  let mut p := {}
  for ((_,f),value) in inputs do
    if (integers.storage.lookup f).isSome then continue
    let formal ← liftM <| resolve f
    if let .var param := formal then
      if (integers.storage.lookup param).isSome then continue
    let source := if formal matches .var _ then scalar else h
    if let some ty := source.declared (h.term value) then
      bindings ← liftM <| bind bindings formal ty
    else p ← h.addPeer p value (formal,value)
  -- Match each group against the parameters open at the start of that group.
  let bindGroup := fun (initial : FieldTypes) (peers : Array (Core.Ty × α)) => do
    let mut row := initial
    for (formal,value) in peers do
      if (Core.TypeGrowth.variables formal).any (fun (p,_) => (initial.storage.lookup p).isNone) then
        let source := if formal matches .var _ then scalar else h
        row ← liftM <| bind row formal (← source.ordinary value)
    return row
  bindings ← bindGroup bindings p.typed
  -- Written fields can supply omitted parameters before literal defaults.
  if lexical then
    for ((_,f),x) in inputs do
      let missing := c.shape.parameters.filter fun p => (bindings.storage.lookup p).isNone
      if missing.isEmpty then break
      if appliedParameter missing f then
        let ty ← (scalar.declared (h.term x)).elim (scalar.ordinary x) pure
        bindings ← liftM <| c.matchField calls scope bindings f ty
  for peers in [p.floats,p.signed,p.literals] do bindings ← bindGroup bindings peers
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
@[inline] def NamedConstructor.prepare {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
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
def OperandHints.nestedHints {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] (h : OperandHints m α)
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
    if let some (t,promoted) ← typed.integerInputs? c param peers then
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
      if let some ty := resolved.inputHint f then hints := hints.insert f.name ty
  return hints

/-- The typed peers of a single open result can supply its width. -/
private def Callables.resultPeers? (s : Callables) (c : Callable)
    (inputs : List (Source.Formal × α)) : Option (String × List (Source.Formal × α)) := do
  let [out] := c.successResults | none
  let some (.var param) := out.type.bind (s.formalType? c) | none
  let group ← (s.peerGroups c [param] inputs).head?
  guard !group.2.isEmpty
  return group

/-- Inspect a producer's result before evaluating its operands.
    Contextual literals can take their type from a later operand. -/
def OperandHints.producedType? {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] (h : OperandHints m α)
    (callee : Callable) (arguments : m (List α)) : m (Option String) := do
  let mut c := callee
  unless c.typeParams.isEmpty do
    let inputs := c.inputs.zip (← arguments)
    let mut promoted : Std.HashMap String String := {}
    if let some (param,peers) := h.calls.resultPeers? c inputs then
      let h := if peers.all (fun (f,_) => c.mode f matches .read | .value) then h.valuePeers else h
      let matched := inputs.any fun (f,_) => f.type.any (appliedParameter [param])
      if peers matches _ :: _ :: _ then
        if let some (t,convert) ← h.integerInputs? c param peers then
          unless matched do return some t
          for (f,_) in convert do promoted := promoted.insert f.name t
      -- A matching argument may retain a different spelling of the
      -- same storage. Consult the worker's matcher after promotion.
      unless matched do
        if let first :: rest ← h.peerTypes (peers.map Prod.snd) then
          let first := unanchored first
          for next in rest do
            unless h.calls.inlineResult first (unanchored next) do
              let name := h.calls.nominals.visible
              liftM (.error s!"'{param}' matches both '{name first}' and '{name next}'. Supply a type argument." : Except String Unit)
          return some first
    let mut p := {}
    for (f,x) in inputs do
      let source := if h.calls.readsScalar c f then h.valuePeers else h
      let ty ← (promoted[f.name]?).elim (source.ordinary x) pure
      p ← h.addPeer p x (f,ty)
    let .ok instance_ := h.calls.inferExpression c p.typed none (defaults := p.defaults) | return none
    c := instance_
  let [out] := c.successResults | return none
  return out.type <|> c.frame.resultType out.name

end Vive.Surface.Frame
