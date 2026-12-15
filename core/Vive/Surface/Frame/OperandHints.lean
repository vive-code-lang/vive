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
  writtenCall : Token → Array Expr → Option String → m (Option String) → m (Option String)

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

private def scalarRead (ty : Core.Ty) := ty.isScalar || (ty matches .var _)

private def Callables.readType? (s : Callables) (c : Callable) (f : Source.Formal) : Option Core.Ty := do
  guard (c.mode f matches .read | .value)
  f.type.bind (s.formalType? c)

private def NamedConstructor.spelling (c : NamedConstructor) :=
  (c.written? <|> c.tag).getD ".(...)"

private abbrev Callables.hasArguments (s : Callables) :=
  AliasScope.hasArguments s.aliasScope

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

private def Callables.peerParameter? (s : Callables) (c : Callable) (raw : String) : Option String := do
  if c.typeParams.contains raw then return raw
  guard (!s.aliases.isEmpty && raw.back == '>')
  let .var p ← s.formalType? c raw | none
  -- An alias can also bind an argument invisible in its storage.
  guard (!needsTypeArgument (c.typeParams.erase p) raw)
  return p

/-- A parameter used inside a structured input needs structural inference.
    Group the remaining operands by their complete parameter type. -/
private def Callables.peerGroups (s : Callables) (c : Callable) (params : List String)
    (inputs : List (Source.Formal × α)) : List (String × List (Source.Formal × α)) := Id.run do
  if c.frame.member.isSome then return []
  if let [p] := params then
    if inputs.all (fun pair => pair.1.type == some p) then return [(p,inputs)]
  let mut groups := Std.HashMap.ofList (params.map fun p => (p,[]))
  for pair in inputs do
    let some ty := pair.1.type | continue
    let some t := if groups.contains ty then some (.var ty) else s.formalType? c ty | return []
    if let .var p := t then
      if let some peers := groups[p]? then groups := groups.insert p (pair :: peers)
    else
      for (p,_) in Core.TypeGrowth.variables t do groups := groups.erase p
  return params.filterMap fun p => groups[p]?.map fun peers => (p,peers.reverse)

private structure PeerWidth (α : Type) where
  promotion : Option (String × List α) := none
  observed : List (α × String) := []

/-- Select storage and its first written application before contextualizing
    literals. Check each input against the final integer type,
    since two restricted ranges may share a wider third peer. -/
@[specialize] private def Callables.scalarPeers [MonadLiftT (Except String) m]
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

/-- Match a computed operand at the same scalar width as its worker. -/
private def OperandContext.writtenPeers (c : Callable) (inputs : TypeEvidence) : TypeEvidence := Id.run do
  let some (_,first) := inputs[0]? | return inputs
  if inputs.all (·.2 == first) then return inputs
  let mut selected := #[]
  for (param,peers) in h.calls.peerGroups c c.typeParams inputs.toList do
    unless peers matches _ :: _ :: _ do continue
    let .ok w := h.calls.scalarPeers (m := Except String) h.shapes param peers
      (fun (_,t) => pure (some t)) | continue
    let some (ty,_) := w.promotion | continue
    if let some row := peers.find? (·.2 == ty) then selected := selected.push row
  return selected ++ inputs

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

/-- Treat a constructor's fields as value inputs when matching its arguments. -/
private def NamedConstructor.signature (c : NamedConstructor) (calls : Callables)
    (fields : List (String × String)) : Callable :=
  let typeParams := c.shape.parameters
  let inputs := fields.map fun (name,ty) =>
    Source.Field.slot {name,type := some ty,live := true,mode := .value}
  let result := calls.spelling (.named c.family (typeParams.map .var))
  let out := Source.Field.slot {name := anonymousResult, type := some result, live := false}
  let roles := (constructorCall? c.shape.constructorDefaults).getD {}
  let frame := { (default : Source.Signature) with entry := inputs ++ [out], logical := some {roles with success := [anonymousResult]}}
  { (default : Callable) with typeParams,frame}

private def Callable.onlyResult? (c : Callable) : Option String := do
  let [out] := c.successResults | none
  out.type <|> c.frame.resultType out.name

private abbrev Callables.substitution? (s : Callables) (c : Callable)
    (inputs defaults : TypeEvidence) (complete := false) (lexical := false) :=
  let params := if lexical then openArgument :: s.parameters else s.parameters
  (c.inferArguments inputs defaults s.associated s.captured params s.aliasScope complete).toOption

private def Callables.inferredResult? (s : Callables) (c : Callable)
    (inputs defaults : TypeEvidence) (lexical := false) : Option String := do
  let (resolved,args,_) ← s.substitution? c inputs defaults (lexical := lexical)
  let ty ← resolved.onlyResult?
  if lexical then guard (resolved.typeParams.isEmpty || !args.isEmpty)
  else guard (!needsTypeArgument resolved.typeParams (unanchored ty))
  let missing := if lexical then resolved.typeParams.map fun p => (p,openArgument) else []
  if args.isEmpty then some ty else (specializeAnnotation (args ++ missing) ty).toOption

private def OperandContext.writtenSource? (t : Token) (args : List Expr)
    (expected : Option String) : m (Option (String ⊕ (Callable × Option Expr))) := do
  if let .fromBits ty := t.role then return some (.inl ty)
  let received := if t.text == "." then do
    let (ty,.named ctor) ← constructorType? h.shapes h.calls t expected | none
    some (ty,ctor)
    else contextualCase? h.shapes t expected
  let construct : String → NamedConstructor → Option (String ⊕ (Callable × Option Expr)) := fun name ctor => do
    unless ctor.needsInference do return .inl name
    -- Untyped fields identify the family without supplying arguments.
    if expected.isSome && args.all (· matches .literal ..) then
      guard (expected == some openArgument)
      return .inl (h.calls.spelling (.named ctor.family (ctor.shape.parameters.map fun _ => .var openArgument)))
    let fields ← (ctor.shape.fields ctor.spelling ctor.tag).toOption
    return .inr (ctor.signature h.calls fields,none)
  if let some (_,c) := received then
    -- The destination supplies the family. Match its arguments from the fields.
    return construct c.family {c with args := []}
  if let some worker ← h.lexicalCallee? t args then return some (.inr worker)
  let target ← h.target t
  let bound := fun n => pure (!t.isConstructor && h.calls.contains n)
  if let some ty ← h.shapes.numericConstructor? h.calls.nominals bound target then return some (.inl ty)
  let some (name,.named ctor) := constructorType? h.shapes h.calls t none | return none
  return construct name ctor

private def Callables.receiving? (s : Callables) (c : Callable) (f out : Source.Formal)
    (e : Expr) (expected : Option String) : Option String := do
  guard !(e matches .name .. | .literal ..)
  let decl ← f.type
  let some target := expected | return decl
  if f.type == out.type || (target == openArgument && c.typeParams.contains decl) then return target
  if expected == out.type || target == openArgument then return decl
  let some (_,args,_) := s.substitution? c #[(out,target)] #[] (lexical := true) | return decl
  (specializeAnnotation args decl).toOption

private def openFields (ty : String) :=
  ty.contains '#' && (ty.splitOn openArgument).length > 1

/-- Treat open fields as independent parameters. A peer may reorder
    them through an alias. Substitute into the original application
    to keep the typed arguments that its storage omits. -/
private def Callables.fillPeer (s : Callables) (actual target : String) : String := Id.run do
  if actual == target || !actual.contains '#' then return actual
  let head :: next :: rest := actual.splitOn openArgument | return actual
  let fields := next :: rest
  let names := fields.mapIdx fun i _ => openArgument ++ toString i
  let raw := head ++ String.join (names.zipWith (· ++ ·) fields)
  let .ok ty := Core.parseTy (names ++ s.parameters) raw | return actual
  let .ok peer := Core.parseTy (openArgument :: s.parameters) target | return actual
  let aligned := do
    let aliases ← s.aliasScope
    aliases.inputs? (← aliases.get.toOption) ty ty peer
  let (formal,value) := aligned.getD (ty,peer)
  let bind := fun (bs : Core.TypeBindings.Env) (p : String) (t : Core.Ty) =>
    if names.contains p && t != .var openArgument && (bs.lookup p).isNone then (p,t) :: bs else bs
  let known : Core.TypeBindings.Env := Core.TypeBindings.gather (m := Id) bind [] formal value
  if known.isEmpty then return actual
  return s.spelling (ty.subst (known ++ names.map fun p => (p,Core.Ty.var openArgument)))

private def OperandContext.aggregate (ty : String) :=
  !openFields ty && !h.shapes.isScalar ty && h.calls.aggregateInput ty

/-- A shared parameter identifies contextual constructors. Match
    the typed fields of its operands before applying defaults. -/
private def OperandContext.writtenTypes (peers : List β) (parameter : β → Option String)
    (query : Option String → β → m (Option String)) : m (List (β × String)) := do
  let rows ← peers.mapM fun x => do return (x,← query none x)
  let mut targets : Std.HashMap String String := {}
  let some (_,first) := rows.head? | return []
  if rows.any (·.2 != first) then
    for (x,raw) in rows do
      let some p := parameter x | continue
      if let some t := raw then
        if let some prior := targets[p]? then
          -- A fully typed field may widen when the producer receives
          -- another aggregate. Inspect that producer before projecting.
          if openFields prior then
            targets := targets.insert p (if openFields t then h.calls.fillPeer prior t else t)
          else if t != prior && h.aggregate t && !h.calls.inlineResult t prior then return []
        else if openFields t || h.aggregate t then targets := targets.insert p t
  if targets.isEmpty then return rows.filterMap fun (x,t) => t.map (x,·)
  -- A later contextual constructor can type an open field of the
  -- first operand. Complete that family before projecting it.
  for (x,raw) in rows do
    if raw.isSome then continue
    let some p := parameter x | continue
    let some target := targets[p]? | continue
    unless openFields target do continue
    if let some t ← query (some target) x then
      targets := targets.insert p (h.calls.fillPeer target t)
  rows.filterMapM fun (x,raw) => do
    if let some target := (parameter x).bind (fun p => targets[p]?) then
      let actual ← if raw.isSome then pure raw else query (some target) x
      return actual.map fun t =>
        let supplied := h.calls.fillPeer t target
        -- A contextual field can supply arguments erased by storage.
        -- A narrower field still widens to the complete peer.
        let fixed := raw.all openFields && !openFields target && supplied != target
        (x,if fixed && !h.calls.inlineResult supplied target then target else supplied)
    return raw.map (x,·)

private def OperandContext.writtenInput? (t : Token) (args : List Expr) (expected : Option String)
    (input : Option String → {x // x ∈ args} → m (Option String)) : m (Option String) :=
  h.writtenCall t ⟨args⟩ expected do
    if contextualConstructor t.text then
      let elem := expected.bind fun ty => (h.calls.indexedElement? h.shapes ty).map Prod.snd
      if t.text == "[]" || elem.isSome then
        let openElem := expected.filter (· == openArgument)
        let elem := elem <|> openElem
        let rows ← h.writtenTypes args.attach (fun _ => some "") fun peer x => input (peer <|> elem) x
        let mut selected := none
        for (_,raw) in rows do
          let t := (h.scalarLoan? raw).getD raw
          if let some u := selected then
            unless h.calls.prefers u t (h.shapes.integerFit (some u) (some t)) do continue
          selected := some t
        let some ty := selected <|> openElem | return none
        let .ok item := Core.parseTy h.calls.parameters ty | return none
        return some (h.calls.spelling (.array args.length item))
    let some source ← h.writtenSource? t args expected | return none
    if let .inl ty := source then return some ty
    let .inr (c,receiver) := source | return none
    let [out] := c.successResults | return none
    let some ty := out.type | return none
    let ty := unanchored ty
    if !needsTypeArgument c.typeParams ty then return some ty
    let some slots := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args receiver | return none
    let relevant := slots.filter fun (f,_,_) => f.type.any (needsTypeArgument c.typeParams)
    let rows ← h.writtenTypes relevant (fun (f,_,_) => f.type.bind (h.calls.peerParameter? c))
      fun peer (f,e,source) => do
        let context := peer <|> h.calls.receiving? c f out e expected
        if let some x := source then input context x else pure (h.declared e)
    if rows.isEmpty then
      -- A query for the family of an open parameter can use an
      -- untyped constructor. Its fields supply no written arguments.
      unless expected == some openArgument && ty.back == '>' && h.aggregate ty do return none
      return (specializeAnnotation (c.typeParams.map (·,openArgument)) ty).toOption
    let mut provided := #[]
    for ((f,_,_),actual) in rows do
      let actual := match h.scalarLoan? actual with
        | some t => if (h.calls.readType? c f).any scalarRead then t else actual
        | none => actual
      provided := provided.push (f,actual)
    return h.calls.inferredResult? c (h.writtenPeers c provided) #[] true

/-- Selection reads the producer's storage. An open field can refine
    its spelling once a peer has identified the complete aggregate. -/
private def OperandContext.projectedType? (expected t : Option String) : Option String := do
  let ty ← t
  unless openFields ty do return ty
  let peer ← expected.filter h.aggregate
  let supplied := h.calls.fillPeer ty peer
  guard (supplied != peer && h.calls.inlineResult supplied peer)
  return ty

/-- The arms can supply independent fields just like two inputs
    sharing a parameter. Query the other arm in the same family. -/
private def OperandContext.writtenChoice? (a b : Expr)
    (left right : Option String → m (Option String)) : m (Option String) := do
  let rows ← h.writtenTypes [left,right] (fun _ => some "") fun t query => query t
  let [(_,x),(_,y)] := rows | return rows.head?.map Prod.snd
  let some (x,y) := h.valueArms? a b x y | return some x
  return some (h.scalarChoice a b x y)

/-- Match the arguments supplied by an expression before any
    defaults. A producer can leave some of its fields open. -/
private def OperandContext.aliasInput? (h : OperandContext m) (expected : Option String) : Expr → m (Option String)
  | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x | .propagate _ x => h.aliasInput? expected x
  | .call t@{text := "if word", ..} ⟨[test,x,y]⟩ =>
    h.writtenCall t #[test,x,y] expected <|
      h.writtenChoice? x y (fun ctx => h.aliasInput? (ctx <|> expected) x)
        (fun ctx => h.aliasInput? (ctx <|> expected) y)
  | .boolean .. => pure (some "bool")
  | e@(.unary op x) => do
    if op.text == "!" then return some "bool"
    unless arithmeticInput e do return h.declared e
    let t := (← h.aliasInput? none x).map (h.shapes.numberType h.calls.storageType?)
    return if op.text == "-" then t.map arithmeticType else t
  | e@(.binary op x y) => do
    if predicateSyntax e then return some "bool"
    let number := h.shapes.numberType h.calls.storageType?
    Expr.foldInfix arithmeticOperator op x y (fun arg _ => h.aliasInput? none arg) fun op x y first second => do
      let a := first.map number
      if (IntegerOp.shift? op.text).isSome then return a.map arithmeticType
      let b := (← second).map number
      let some t := a <|> b | return none
      return some (h.binaryScalar op.text x y (a.getD t) (b.getD t))
  | e@(.field parent field) => do
    if let some ty := h.declared e then return some ty
    let some ty ← h.aliasInput? none parent | return none
    return h.projectedType? expected (h.shapes.project ty [field.text]).toOption
  | e@(.index parent ..) => do
    if let some ty := h.declared e then return some ty
    let some ty ← h.aliasInput? none parent | return none
    return h.projectedType? expected ((h.calls.indexedElement? h.shapes ty).map Prod.snd)
  | .call t ⟨args⟩ => h.writtenInput? t args expected fun context x => h.aliasInput? context x.val
  | e => pure (h.declared e)
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

private def OperandContext.erasedInput (params : List String)
    (decl : String) (e : Expr) : m Evidence := do
  let some raw ← h.aliasInput? (some decl) e | return .digits false true
  let raw := unanchored raw
  unless h.calls.hasArguments raw do return .digits false false
  let proc := { (default : Callable) with typeParams := params }
  let f : Source.Formal := {name := "", type := some decl, live := false}
  let actual := (h.scalarLoan? raw).getD raw
  let .ok (known,_) := proc.inputBindings #[(f,actual)] #[] h.calls.captured h.calls.parameters h.calls.aliasScope false
    | return .digits false true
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
  let some (.inr (c,receiver)) ← h.writtenSource? t args none | return none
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
      if let some ty := (← h.aliasInput? none e).bind h.calls.storageType? then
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

private def firstOperand : Expr → Expr
  | .unary _ x | .binary _ x _ | .propagate _ x => firstOperand x
  | x => x

private def contextualHead (e : Expr) :=
  match firstOperand e with
  | .name t => t.isBase10
  | .literal .. | .call .. => true
  | _ => false

/-- A fixed producer settles every arithmetic prefix starting with it.
    Look up its result once before selecting receivers along the chain. -/
@[inline] def openPrecision (e : Expr) (context : m (OperandContext m)) : m Bool := do
  unless e matches .binary .. do return false
  let first := firstOperand e
  if first matches .call .. then
    if contextualFloat first || contextualInteger first then return true
    return !((← (← context).evidence first) matches .typed)
  return contextualHead first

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

/-- A trailing integer atom preserves contextual width when it
    introduces neither signedness nor a restriction on float precision. -/
private def sameWidth (lhs rhs : Expr) :=
  integerAtom rhs && ((decimalAtom? rhs).isSome || !contextualFloat lhs) &&
    (!negativeAtom rhs || match lhs with
      | .binary op _ last => negativeAtom last && commonArithmetic op.text
      | _ => false)

private def widthSource : Expr → Expr
  | e@(.binary op a@(.binary ..) b) =>
    if sameWidth a b && (IntegerOp.parse? op.text).isSome then widthSource a else e
  | e => e

/-- A shift's count has its own width. Carry a width through a
    literal suffix only while the prefix keeps the same domain. -/
@[inline] def OperandContext.infixReceiver (width : Option Expr) (op : Token) (lhs rhs : Expr)
    (left right : m String) (target : m (Option String)) : m (Option String × Option Expr) := do
  let source := match width with | some e => e | none => widthSource lhs
  let (other,peer) := if (IntegerOp.shift? op.text).isSome then (lhs,left) else (rhs,right)
  let ty ← h.peerType? source other left peer target
  let keep := match lhs with | .binary _ a b => sameWidth a b | _ => false
  return (ty,if keep then some source else none)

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

def OperandContext.choiceType (a b : Expr) (left right : m String) : m String := do
  -- An individual arm can need an erased argument from its peer.
  -- Match the two before asking either for an ordinary type.
  let candidate := fun (e peer : Expr) =>
    (e matches .call .. | .propagate ..) && !(h.declared peer).any h.shapes.isScalar
  if candidate a b || candidate b a then
    if let some ty ← h.writtenChoice? a b (h.aliasInput? · a) (h.aliasInput? · b) then
      -- A scoped record needs the actual lender from an ordinary query.
      if h.aggregate ty &&
          (h.shapes.referent? ty).all (fun r => r.anchor matches .ordinary) then return ty
  let x ← left
  let y ← right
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

variable [MonadLiftT (Except String) m]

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
    -- A returned loan can bind arguments that the formal's scalar
    -- storage omits. Keep the producer's referent and its lenders.
    if h.calls.erasesArguments && (← h.toOperandContext.lendsResult e) then return none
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

/-- A place, destination or computed peer can identify the aggregate
    family. Match its arguments in the order of the inputs. -/
private def OperandHints.aggregateType? (peers : List β) (operand : β → α)
    (destination : Option String := none) : m (Option String) := do
  let source := h.toOperandContext
  let term := h.term ∘ operand
  let place := peers.findSome? (h.declared ∘ term)
  if place.any h.shapes.isScalar then return none
  let mut family := place.filter source.aggregate <|> destination
  if family.isNone && (peers matches _ :: _ :: _) then
    let mut provisional := none
    for x in peers do
      unless computedInput (term x) && !arithmeticInput (term x) do continue
      let some ty ← source.aliasInput? (some openArgument) (term x) | continue
      if source.aggregate ty then
        family := some ty
        break
      if openFields ty then
        provisional := some (match provisional with
          | none => (x,ty)
          | some (first,earlier) => (first,h.calls.fillPeer earlier ty))
    if family.isNone then
      if let some (first,ty) := provisional then
        -- Even a constructor of literals identifies the family.
        -- Its peers can supply typed fields before any defaults.
        let mut target := ty
        for x in peers do
          if let some t ← source.aliasInput? (some target) (term x) then
            target := h.calls.fillPeer target t
            unless openFields target do break
        if openFields target then
          let mut defaults := {}
          for x in peers do defaults ← h.addPeer defaults (operand x) x
          let x := (defaults.floats[0]? <|> defaults.signed[0]?).getD first
          target := h.calls.fillPeer target (← h.ordinary (operand x))
        family := (some target).filter source.aggregate
  let some target := family | return none
  if h.calls.erasesArguments then
    for x in peers do
      if (h.declared (term x)).isSome then break
      let some ty ← source.aliasInput? (some target) (term x) | continue
      let ty := h.calls.fillPeer ty target
      if h.calls.hasArguments ty && h.calls.inlineResult ty target then return some ty
  return some target

private def OperandHints.scalarInputs (c : Callable) (param : String) (inputs peers : List (Source.Formal × α))
    (hints : Std.HashMap String String := {}) (destination : Option String := none) : m (PeerWidth (Source.Formal × α)) := do
  if let some ty ← h.aggregateType? peers Prod.snd destination then
    unless peers.all (fun (f,_) => f.type.bind (h.calls.peerParameter? c) == some param) do return {}
    return {promotion := some (ty,peers)}
  let floating := c.declaredBounds.contains (.floating,param)
  if floating then
    unless h.calls.aliasScope.any (·.erasesFloat.get) do return {}
    -- With no earlier evidence, peerTypes visits all typed producers.
    if inputs.length == peers.length && hints.isEmpty &&
        peers.all (fun (_,x) => (h.declared (h.term x)).isNone) then return {}
  unless peers.all (fun (f,_) => c.mode f matches .read | .value) do return {}
  h.calls.scalarPeers h.shapes param peers (floating := floating) fun (f,x) =>
    if let some ty := hints[f.name]? then pure (some ty) else h.typedPeer? x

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

private def OperandHints.commonTypes (param : String) (values : List α)
    (floating := false) : m (List String) := do
  unless values matches _ :: _ :: _ do return ← h.peerTypes values
  let literals := values.foldlM (fun signed x => (literalSign? (h.term x)).map (· || signed)) false
  if let some signed := literals then return [if signed then "i64" else "word"]
  if let some t ← h.aggregateType? values id then return [t]
  let entries := values.mapIdx fun i x => (i,x)
  let width ← h.calls.scalarPeers h.shapes param entries (h.typedPeer? ∘ Prod.snd) floating
  if let some (t,_) := width.promotion then return [t]
  if width.observed.isEmpty then return ← h.peerTypes values
  -- Reuse ordinary queries. Each peer can itself be a nested producer.
  let known := Std.HashMap.ofList (width.observed.map fun ((i,_),ty) => (i,ty))
  let typed : OperandHints m (Nat × α) :=
    ⟨h.toOperandContext,h.term ∘ Prod.snd,fun (i,x) => (known[i]?).elim (h.ordinary x) pure⟩
  typed.peerTypes entries

/-- A known place or computed value supplies the type of the other
    elements. Shared octet views make a local table of byte descriptors. -/
def OperandHints.arrayType (values : List α) : m String := do
  let h := h.valuePeers
  let types ← h.commonTypes "array element" values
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
  let outputs := if results.any Option.isSome then c.successResults.zip results else []
  let typed := if hints.isEmpty then h else h.valuePeers
  for (param,peers) in h.calls.peerGroups c c.typeParams inputs do
    let some (first,_) := peers.head? | continue
    let destination := outputs.findSome? fun (f,t) =>
      if f.type == some param then t.filter h.calls.aggregateInput else none
    let width ← typed.scalarInputs c param inputs peers hints destination
    let some (selected,promoted) := width.promotion | continue
    known := known.push (first,selected)
    if h.calls.erasesArguments then
      for ((f,x),t) in width.observed do
        if computedInput (h.term x) && h.calls.hasArguments t then
          hints := hints.insert f.name t
    for (f,_) in promoted do hints := hints.insert f.name selected
  if known.size == c.typeParams.length then return hints
  unless inputs.any (fun (f,x) => c.needsContext f (h.term x) && (c.inputHint f).isNone) do return hints
  let structured := inputs.any fun (f,x) =>
    f.type.any (appliedParameter c.typeParams) && (h.declared (h.term x)).isNone
  -- A concrete scalar fixes its storage even when an earlier
  -- constructor can take that width for a narrower field.
  let mut pending := c.typeParams
  if structured then
    for (f,x) in inputs do
      let some p := f.type.filter c.typeParams.contains | continue
      let e := h.term x
      let some ty ← if let some t := hints[f.name]? <|> h.declared e then pure (some t)
        else if e matches .literal .. then pure none else h.toOperandContext.aliasInput? f.type e | continue
      let some t := h.shapes.scalar? ty | continue
      known := known.push (f,if h.calls.erasesArguments then h.calls.spelling t else ty)
      unless h.calls.erasesArguments do pending := pending.erase p
  for (f,x) in inputs do
    if let some ty := hints[f.name]? <|> h.declared (h.term x) then known := known.push (f,ty)
    else if (h.term x matches .window .. | .unary {text := "edit", ..} (.window ..)) &&
        f.type.any (appliedParameter c.typeParams) then
      known := known.push (f, ← h.ordinary x)
    else if structured && f.type.any (needsTypeArgument pending) then
      -- Match written inputs in declaration order before applying defaults.
      if let some ty ← h.toOperandContext.aliasInput? f.type (h.term x) then
        -- A whole argument needs all its fields. Expansion could
        -- erase an open field before a complete referent supplies it.
        unless openFields ty && (f.type.bind (h.calls.peerParameter? c)).isSome do
          known := known.push (f,ty)
  for (f,ty?) in outputs do
    if let some ty := ty? then known := known.push (f,ty)
  -- A lone input without a destination has no peer.
  if known.isEmpty && (inputs matches [_]) then return hints
  let mut selection := (c,[],false)
  unless known.isEmpty do
    let some instance_ := h.calls.substitution? c known #[] complete | return hints
    selection := instance_
  unless selection.1.typeParams.isEmpty do
    let mut p := {}
    for (f,x) in inputs do p ← h.addPeer p x (f,x)
    let contextual := p.defaults
    let wanted := selection.1.typeParams.filter fun param =>
      contextual.any fun (f,_) => f.type.any (needsTypeArgument [param])
    unless wanted.isEmpty do
      let supplied := fun (xs : Array (Source.Formal × α)) => xs.filterMapM fun (f,x) => do
        if f.type.any (needsTypeArgument wanted) && (h.declared (h.term x)).isNone then
          return some (f, ← h.ordinary x)
        return none
      let typed ← supplied p.typed
      let literals := if structured then p.literals.filter fun (f,_) => f.type.any c.typeParams.contains else #[]
      let defaults ← supplied (p.floats ++ p.signed ++ literals)
      let some instance_ := h.calls.substitution? c (known ++ typed) defaults complete | return hints
      selection := instance_
  let (resolved,bindings,_) := selection
  for (f,x) in resolved.inputs.zip args do
    if !hints.contains f.name && resolved.needsContext f (h.term x) then
      let .ok ty := f.type.mapM (specializeAnnotation bindings) | continue
      let f := {f with type := ty}
      if let some ty := resolved.inputType? h.calls h.shapes (h.term x) f (resolved.inputHint f) then
        hints := hints.insert f.name ty
  return hints

/-- Match a producer at the same widths and with the same written
    arguments as the worker or constructor that computes it. -/
private def OperandHints.arguments (proc : Callable) (values : List α) : m (TypeEvidence × TypeEvidence) := do
  let inputs := proc.inputs.zip values
  let hints ← if inputs.any (fun (f,x) => proc.needsContext f (h.term x)) then
    h.nestedHints proc values []
    else pure {}
  let mut peers : Peers (Source.Formal × String) := {}
  for (f,x) in inputs do
    unless f.type.any (needsTypeArgument proc.typeParams) do continue
    let source := if (h.calls.readType? proc f).any scalarRead then h.valuePeers else h
    if let some t := source.declared (h.term x) <|> hints[f.name]? then
      peers := {peers with typed := peers.typed.push (f,t)}
    else peers ← h.addPeer peers x (f,← source.ordinary x)
  let selected := h.toOperandContext.writtenPeers proc peers.typed
  return (selected,peers.defaults)

/-- Fields fix scalar storage, then supply their written arguments
    in declaration order. Literal defaults fill the remaining parameters. -/
private def NamedConstructor.infer (c : NamedConstructor) (h : OperandHints m α)
    (fields : List (String × String)) (values : List α) : m (List Core.Ty) := do
  let proc := c.signature h.calls fields
  let (selected,defaults) ← h.arguments proc values
  let (bindings,_) ← liftM <| proc.inputBindings selected defaults
    h.calls.captured h.calls.parameters h.calls.aliasScope false
  liftM <| proc.typeParams.mapM (m := Except String) fun p => do
    let some t := bindings.lookup p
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

private def inputAnchor (place : String → String) (e : Expr) (fallback : String) :=
  let e := match e with
    | .unary {text := "edit", ..} x => x
    | x => x
  (storagePlace? e).elim fallback (fun t => place t.text)

/-- Stage scoped products in the caller's places. A later lender
    can already have a name even before it supplies an input slot. -/
@[inline] def Callable.inputStorage (c : Callable) (f : Source.Formal)
    (hints : Std.HashMap String String) (slot : String → Option String)
    (place : String → String) (term : Nat → Option Expr) : Source.Formal × Option String := Id.run do
  let hint := c.inputHint f <|> hints[f.name]?
  let some ty := hint | return (f,hint)
  unless ty.contains '@' do return (f,hint)
  let target := reanchor ty fun key => Id.run do
    if let some n := slot key then return n
    let some e := (c.inputs.findIdx? (·.name == key)).bind term | return key
    return inputAnchor place e key
  return ({f with type := some target},some target)

/-- A choice allocates the common result slot before either call.
    Core derives a reference's lenders from the actual inputs.
    A scoped product must already name the caller's view slots. -/
@[inline] private def OperandHints.resultHint? (place : String → String) (result : Option String)
    (inputs : m (List (Source.Formal × α))) : m (Option String) := do
  let some ty := result | return none
  unless ty.contains '@' do return some ty
  if let some kind := h.calls.storageType? ty then
    if kind matches .ref _ then return some (unanchored ty)
    if kind.isLoan then return some ty
  let actuals ← inputs
  return some (reanchor ty fun name => Id.run do
    let some (_,x) := actuals.find? (fun (f,_) => f.name == name) | return name
    return inputAnchor place (h.term x) name)

/-- Inspect a producer's result before evaluating its operands.
    Contextual literals can take their type from a later operand. -/
def OperandHints.producedType? (place : String → String) (c : Callable) (arguments : m (List α)) : m (Option String) := do
  if c.typeParams.isEmpty then
    return ← h.resultHint? place c.onlyResult? (do return c.inputs.zip (← arguments))
  let values ← arguments
  let inputs := c.inputs.zip values
  if let some p := c.onlyResult? then
    if c.frame.member.isNone && c.typeParams.contains p &&
        inputs.all (fun (f,_) => f.type == some p && (c.mode f matches .read | .value)) then
      let types ← h.valuePeers.commonTypes p values (c.declaredBounds.contains (.floating,p))
      if let t :: _ := types then return some (unanchored t)
  let (typed,defaults) ← h.arguments c values
  h.resultHint? place (h.calls.inferredResult? c typed defaults) (pure inputs)

end Vive.Surface.Frame
