-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Children
import Vive.Core.TypeGrowth.Variables
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.CallScope.Views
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
  writtenCall : Token → Array Expr → Option String → m OperandType → m OperandType

/-- An operand can supply its ordinary type when no place fixes the context. -/
structure OperandHints (m : Type → Type) (α : Type) extends OperandContext m where
  term : α → Expr
  ordinary : α → m String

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

private abbrev fixedType (ty : String) : OperandType := ⟨some ty,.typed⟩

private def Evidence.join : Evidence → Evidence → Evidence
  | .typed, _ | _, .typed => .typed
  | .floating, _ | _, .floating => .floating
  | .contextual, _ | _, .contextual => .contextual
  | .signed, _ | _, .signed => .signed
  | _, _ => .digits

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

/-- A named host selection keeps the same type arguments as the inline operand. -/
@[inline] def OperandContext.hostBinding (e : Expr) (storage : Core.Ty) : String :=
  let written := if h.calls.erasesArguments then h.declared e else none
  written.getD (h.calls.hostStorage storage)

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
    if h.calls.storageType? x == some (.slice .octet) then
      if let some ty := (h.calls.storageType? y).filter Core.Ty.readsOctets then
        return h.calls.windowSpelling x ty none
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
private def Callables.peerGroups (s : Callables) (c : Callable)
    (inputs : List (Source.Formal × α)) : List (String × List (Source.Formal × α)) := Id.run do
  if c.frame.member.isSome then return []
  let params := c.typeParams
  let some (first,_) := inputs.head? | return []
  if inputs.all (fun (f,_) => f.type == first.type) then
    let some raw := first.type | return []
    if params.contains raw then return [(raw,inputs)]
    let some (.var p) := s.formalType? c raw | return []
    return if params.contains p then [(p,inputs)] else []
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
  ty : String
  promoted : List α
  observed : List (α × String) := []

/-- Select storage and its first written application before contextualizing
    literals. Check each input against the final integer type,
    since two restricted ranges may share a wider third peer. -/
@[specialize] private def Callables.scalarPeers [MonadLiftT (Except String) m]
    (s : Callables) (shapes : RecordShapes) (param : String) (peers : List β)
    (typeOf : β → m (Option String)) (floating := false) : m (Option (PeerWidth β)) := do
  let mut selected : Option (String × Core.Ty) := none
  let mut integer := !floating
  let mut shared := true
  let mut types := []
  let mut hints := []
  for peer in peers do
    let some ty ← typeOf peer | hints := peer :: hints; continue
    types := (peer,ty) :: types
    if selected.any (·.1 == ty) then continue
    let some carrier := shapes.scalar? ty | return none
    -- A Boolean can join an integer group without choosing a width.
    unless shapes.integerCarrier carrier || (carrier matches .boolean) do
      unless s.erasesArguments do return none
      integer := false
    let some (a,old) := selected | selected := some (ty,carrier); continue
    let fit := scalarFit old carrier false
    shared := shared && (fit matches .identity)
    unless integer || shared do return none
    if s.prefers a ty fit then selected := some (ty,carrier)
  let some (t,kind) := selected | return none
  unless (integer && !(kind matches .boolean)) || s.hasArguments t do return none
  if shared then return some ⟨t,hints,types⟩
  for (peer,ty) in types do
    if ty == t then continue
    match shapes.integerFit (some ty) (some t) with
    | .identity => pure ()
    | .wider _ => hints := peer :: hints
    | .checked =>
      let name := s.nominals.visible
      liftM (.error s!"'{param}' matches both '{name t}' and '{name ty}'. Convert the operands to one integer type." : Except String Unit)
  return some ⟨t,hints,types⟩

/-- A scalar can fix an open field or widen to storage already supplied
    by a field, element or loan. Erased arguments contribute no width. -/
private def OperandContext.storedPeers (c : Callable) (inputs : TypeEvidence) :
    TypeEvidence × List String := Id.run do
  let scalars := inputs.filterMap fun (f,ty) => do
    let t ← h.shapes.scalar? ty
    let raw ← f.type
    let .var p ← h.calls.formalType? c raw | none
    return (f,p,ty,t)
  if scalars.isEmpty || scalars.size == inputs.size then return (inputs,[])
  let mut widths := scalars.toList.map fun (_,p,_,t) => (p,t)
  let widen := fun (bs : Core.TypeBindings.Env) p t =>
    if (bs.lookup p).any (fun old => (scalarFit old t false).promotion?.isSome) then (p,t) :: bs else bs
  for (f,ty) in inputs do
    let some raw := f.type.filter (appliedParameter c.typeParams) | continue
    let some formal := h.calls.formalType? c raw | continue
    let some actual := h.calls.storageType? ty | continue
    widths := Core.TypeBindings.gather (m := Id) widen widths formal.referent actual.referent
  let mut first := #[]
  let mut wider := []
  for (f,p,ty,t) in scalars do
    let u := (widths.lookup p).getD t
    let spell := if t == u && !h.calls.erasesArguments then ty else h.calls.spelling u
    first := first.push (f,spell)
    if (c.mode f matches .read | .value) && (scalarFit t u false).promotion?.isSome then
      wider := f.name :: wider
  return (first ++ inputs,wider)

/-- Match a computed operand at the same scalar width as its worker. -/
private def OperandContext.writtenPeers (c : Callable) (inputs : TypeEvidence) : TypeEvidence := Id.run do
  let some (_,first) := inputs[0]? | return inputs
  if inputs.all (·.2 == first) then return inputs
  let mut selected := #[]
  for (param,peers) in h.calls.peerGroups c inputs.toList do
    unless peers matches _ :: _ :: _ do continue
    let .ok (some w) := h.calls.scalarPeers (m := Except String) h.shapes param peers
      (fun (_,t) => pure (some t)) | continue
    if let some row := peers.find? (·.2 == w.ty) then selected := selected.push row
    -- A complete scalar group has no separate structural width.
    if peers.length == inputs.size then return selected ++ inputs
  let supplied := if inputs.any (fun (f,_) => f.type.any (appliedParameter c.typeParams))
    then (h.storedPeers c inputs).1 else inputs
  return selected ++ supplied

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
  return TypeNames.substitute (args ++ missing) ty

private def OperandContext.writtenSource? (t : Token) (args : List Expr)
    (expected : Option String) : m (Option (OperandType ⊕ (Callable × Option Expr))) := do
  if let .fromBits ty := t.role then return some (.inl (fixedType ty))
  if t.isIntrinsic then
    if let some kind := ResidentRead.ofName? t.text then
      return (h.calls.itemType? kind (args.head?.bind h.declared)).map fun ty => .inl (fixedType ty)
  let received := if t.text == "." then do
    let (ty,.named ctor) ← constructorType? h.shapes h.calls t expected | none
    some (ty,ctor)
    else contextualCase? h.shapes t expected
  let construct : String → NamedConstructor → Option (OperandType ⊕ (Callable × Option Expr)) := fun name ctor => do
    unless ctor.needsInference do return .inl (fixedType name)
    if args.all (· matches .literal ..) then
      let family := if expected == some openArgument then
        some (h.calls.spelling (.named ctor.family (ctor.shape.parameters.map fun _ => .var openArgument)))
        else none
      return .inl ⟨family,.digits⟩
    let fields ← (ctor.shape.fields ctor.spelling ctor.tag).toOption
    return .inr (ctor.signature h.calls fields,none)
  if let some (_,c) := received then
    -- The destination supplies the family. Match its arguments from the fields.
    return construct c.family {c with args := []}
  if let some worker ← h.lexicalCallee? t args then return some (.inr worker)
  let target ← h.target t
  let bound := fun n => pure (!t.isConstructor && h.calls.contains n)
  if let some ty ← h.shapes.numericConstructor? h.calls.nominals bound target then return some (.inl (fixedType ty))
  let some (name,.named ctor) := constructorType? h.shapes h.calls t none | return none
  return construct name ctor

private def Callables.receiving? (s : Callables) (c : Callable) (f out : Source.Formal)
    (e : Expr) (expected : Option String) : Option String := do
  guard !(e matches .name .. | .literal ..)
  let decl ← f.type
  let some target := expected | return decl
  if f.type == out.type || (target == openArgument && c.typeParams.contains decl) then return target
  if expected == out.type then return decl
  if target == openArgument then
    return TypeNames.substitute (c.typeParams.map (·,openArgument)) decl
  let some (_,args,_) := s.substitution? c #[(out,target)] #[] (lexical := true) | return decl
  return TypeNames.substitute args decl

private def openFields (ty : String) :=
  ty.contains '#' && (ty.splitOn openArgument).length > 1

/-- Treat open fields as independent parameters. A peer may reorder
    them through an alias. Substitute into the original application
    to keep the typed arguments that its storage omits. -/
private def Callables.fillPeer (s : Callables) (actual target : String) (others : List String := []) : String := Id.run do
  if actual == target || !actual.contains '#' then return actual
  let head :: next :: rest := actual.splitOn openArgument | return actual
  let fields := next :: rest
  let names := fields.mapIdx fun i _ => openArgument ++ toString i
  let raw := head ++ String.join (names.zipWith (· ++ ·) fields)
  let formal : Source.Formal := {name := "", type := some raw, live := false}
  let c := { (default : Callable) with typeParams := names }
  let some (proc,args,_) := s.substitution? c #[(formal,target)] #[] (lexical := true) | return actual
  let args := if others.isEmpty then args else
    let rank := fun (ty : String) => if ty == "word" then 0 else if ty == "i64" then 1 else 2
    let more := others.flatMap fun ty =>
      ((s.substitution? c #[(formal,ty)] #[] (lexical := true)).map (·.2.1)).getD []
    (args ++ more).mergeSort (fun a b => rank a.2 >= rank b.2)
  if args.isEmpty then return actual
  let remaining := proc.typeParams.map (·,openArgument)
  return TypeNames.substitute (args ++ remaining) raw

private def OperandContext.aggregate (ty : String) :=
  !openFields ty && !h.shapes.isScalar ty && h.calls.aggregateInput ty

/-- A shared parameter identifies contextual constructors. Match
    the typed fields of its operands before applying defaults. -/
private def OperandContext.writtenTypes (peers : List β) (parameter : β → Option String)
    (query : Option String → β → m OperandType) (ordinary : Option (β → m String) := none) :
    m (List (β × String) × Evidence) := do
  let mut rows := []
  let mut kind := Evidence.digits
  for x in peers do
    let item ← query none x
    kind := kind.join item.kind
    rows := (x,item.spelling?) :: rows
  rows := rows.reverse
  let mut targets : Std.HashMap String String := {}
  let some (x,first) := rows.head? | return ([],kind)
  if rows.any (·.2 != first) then
    let some initial := group? rows | return ([],kind)
    targets := initial
  else if let some read := ordinary then
    -- When every producer names the same shape and only digits are open, one sets the defaults.
    if kind matches .digits && first.any openFields then return ([(x,← read x)],kind)
  if targets.isEmpty then return (rows.filterMap (fun (x,t) => t.map (x,·)),kind)
  -- A later contextual constructor can type an open field of the
  -- first operand. Complete that family before projecting it.
  for (x,raw) in rows do
    if raw.any (!openFields ·) then continue
    let some p := parameter x | continue
    let some target := targets[p]? | continue
    unless openFields target && raw != some target do continue
    if let some t := (← query (some target) x).spelling? then
      targets := targets.insert p (h.calls.fillPeer target t)
  let typed ← rows.filterMapM fun (x,raw) => do
    if let some target := (parameter x).bind (fun p => targets[p]?) then
      if raw != some target && raw.all openFields then
        let item ← query (some target) x
        let some t := item.spelling? <|> raw | return none
        let supplied := h.calls.fillPeer t target
        -- Keep erased arguments, but widen narrow fields to a complete peer.
        let fits := supplied == target || openFields target || h.calls.inlineResult supplied target
        return some (x,if fits then supplied else target)
    return raw.map (x,·)
  return (typed,kind)
where
  group? (rows : List (β × Option String)) : Option (Std.HashMap String String) := do
    let mut targets := {}
    for (x,raw) in rows do
      let some t := raw | continue
      let some p := parameter x | continue
      if let some prior := targets[p]? then
        if t == prior then continue
        if openFields prior then
          targets := targets.insert p (if openFields t then h.calls.fillPeer prior t else t)
        else
          guard (!h.aggregate t || h.calls.inlineResult t prior)
      else if openFields t || h.aggregate t then targets := targets.insert p t
    return targets

/-- The first typed input fixes the precision. An application with that
    precision supplies arguments that the storage can omit. -/
private def OperandContext.floatOperands (args : List β) (query : β → m OperandType) : m OperandType := do
  let mut selected : Option String := none
  let mut kind := Evidence.floating
  for x in args do
    let item ← query x
    unless item.kind matches .typed do continue
    kind := .typed
    let some t := item.spelling? | return ⟨none,kind⟩
    let ty := h.shapes.numberType h.calls.storageType? t
    let some fp := h.shapes.floatName? ty | continue
    unless h.calls.erasesArguments do return fixedType fp
    if selected.isNone then selected := some fp
    if selected == some fp && h.calls.hasArguments ty then return fixedType ty
  return ⟨selected,kind⟩

private def OperandContext.writtenInput? (t : Token) (args : List Expr) (expected : Option String)
    (input : Option String → {x // x ∈ args} → m OperandType) : m OperandType := do
  let unknown := fun (k : Evidence) => (⟨none,k⟩ : OperandType)
  if t.intrinsic "static" then return unknown .floating
  if t.floatIntrinsic?.isSome then return ← h.floatOperands args.attach (input none)
  if contextualConstructor t.text then
    let elem := expected.bind fun ty => (h.calls.indexedElement? h.shapes ty).map Prod.snd
    if t.text == "[]" || elem.isSome then
      let openElem := expected.filter (· == openArgument)
      let (rows,k) ← h.writtenTypes args.attach (fun _ => some "") fun p x => input (p <|> elem <|> openElem) x
      let mut selected := none
      for (_,raw) in rows do
        let ty := (h.scalarLoan? raw).getD raw
        if let some u := selected then
          unless h.calls.prefers u ty (h.shapes.integerFit (some u) (some ty)) do continue
        selected := some ty
      let some ty := selected <|> openElem | return unknown k
      let some item := h.calls.writtenType? ty | return unknown k
      return ⟨some (h.calls.spelling (.array args.length item)),k⟩
  let some source ← h.writtenSource? t args expected | return unknown (if t.text == "." then .contextual else .typed)
  if let .inl item := source then return item
  let .inr (c,receiver) := source | return unknown .typed
  let [out] := c.successResults | return unknown .typed
  let some ty := out.type | return unknown .typed
  let ty := unanchored ty
  if !needsTypeArgument c.typeParams ty then return fixedType ty
  let some slots := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args receiver | return unknown .typed
  -- A floating result bound supplies the family, while typed inputs still fix the precision.
  let result := h.calls.formalType? c ty
  let bound := match result with
    | some (.var p) => if c.declaredBounds.contains (.floating,p) then Evidence.floating else .digits
    | _ => .digits
  if let [(f,e,some x)] := slots then
    if c.frame.member.isNone && f.type == out.type && c.typeParams.contains ty &&
        (c.mode f matches .read | .value) then
      let t ← input (h.calls.receiving? c f out e expected) x
      return ⟨t.spelling?.map (fun u => (h.scalarLoan? u).getD u),t.kind.join bound⟩
  let relevant := slots.filter fun (f,_,_) => f.type.any (needsTypeArgument c.typeParams)
  let params := (result.map fun u => (Core.TypeGrowth.variables u).map Prod.fst).getD []
  let (rows,kind) ← h.writtenTypes relevant (fun (f,_,_) => f.type.bind (h.calls.peerParameter? c))
    fun peer (f,e,source) => do
      let context := peer <|> h.calls.receiving? c f out e expected
      let item ← if let some x := source then input context x
        else pure ⟨h.declared e,(literalSign? e).elim .typed (fun b => if b then .signed else .digits)⟩
      let decl := f.type.getD ""
      if f.type == out.type || params.contains decl || (h.calls.formalType? c decl).any
          (fun u => u.anyTerm fun | .var p => params.contains p | _ => false) then return item
      return {item with kind := .digits}
  let kind := if params.isEmpty then .typed else kind.join bound
  if rows.isEmpty then
    unless expected == some openArgument && ty.back == '>' && h.aggregate ty do return unknown kind
    return ⟨some (TypeNames.substitute (c.typeParams.map (·,openArgument)) ty),kind⟩
  let mut provided := #[]
  for ((f,_,_),actual) in rows do
    let actual := match h.scalarLoan? actual with
      | some t => if (h.calls.readType? c f).any scalarRead then t else actual
      | none => actual
    provided := provided.push (f,actual)
  let some (_,first) := provided[0]? | return unknown kind
  let ty := if c.frame.member.isNone && c.typeParams.contains ty && provided.all
      (fun (f,t) => f.type == out.type && t == first) then some first
    else h.calls.inferredResult? c (h.writtenPeers c provided) #[] true
  return ⟨ty,if ty.any (!openFields ·) then .typed else kind⟩

/-- Selection reads the producer's storage. An open field can refine
    its spelling once a peer has identified the complete aggregate. -/
private def OperandContext.projectedType? (expected t : Option String) : Option String := do
  let ty ← t
  unless openFields ty do return ty
  let peer ← expected.filter h.aggregate
  let supplied := h.calls.fillPeer ty peer
  guard (supplied != peer && h.calls.inlineResult supplied peer)
  return ty

private def Callables.heldSpelling (calls : Callables) (x : String) (ty : Core.Ty) :=
  -- A mixed writable choice constructs a fresh raw descriptor.
  if ty != .mutbytes && calls.storageType? x == some ty then unanchored x else calls.windowSpelling x ty none

/-- The arms can supply independent fields just like two inputs
    sharing a parameter. Query the other arm in the same family. -/
private def OperandContext.writtenChoice (a b : Expr)
    (left right : Option String → m OperandType) : m OperandType := do
  let (rows,kind) ← h.writtenTypes [left,right] (fun _ => some "") fun t query => query t
  let [(_,x),(_,y)] := rows | return ⟨rows.head?.map Prod.snd,kind⟩
  let some (x,y) := h.valueArms? a b x y | return ⟨some x,kind⟩
  return ⟨some (h.scalarChoice a b x y),kind⟩

private def OperandContext.declaredStorage? (e : Expr) :=
  (h.declared e).bind h.calls.storageType?

/-- A producer supplies its written arguments and the kind of any
    untyped operands before a receiving slot supplies their defaults. -/
private def OperandContext.inspect (h : OperandContext m) (expected : Option String) : Expr → m OperandType
  | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x => h.inspect expected x
  | e@(.call t@{text := "if word", ..} xs@⟨[_,x,y]⟩) =>
    h.writtenCall t xs expected <| do
      let item ← h.writtenChoice x y (fun ctx => h.inspect (ctx <|> expected) x)
        (fun ctx => h.inspect (ctx <|> expected) y)
      let some first := item.spelling? | return item
      unless (h.calls.storageType? first).any Callables.byteStorage do return item
      let some ty := h.calls.heldDescriptor? (m := Id) h.declaredStorage? e | return item
      return {item with spelling? := some (h.calls.heldSpelling first ty)}
  | .literal .. => pure ⟨none,.digits⟩
  | .boolean .. => pure (fixedType "bool")
  | e@(.name t) => pure ⟨h.declared e,if t.isDecimal then .floating else .typed⟩
  | e@(.window parent ..) | e@(.unary {text := "edit", ..} (.window parent ..)) => do
    if let some ty := h.declared e then return fixedType ty
    let src ← h.inspect none parent
    return ⟨src.spelling?.bind (fun t => (h.calls.window? t (e matches .unary ..)).map Prod.snd),.typed⟩
  | e@(.field parent field) | e@(.unary {text := "edit", ..} (.field parent field)) => do
    let edit := e matches .unary ..
    if let .endpoint ty := field.role then
      unless edit do return fixedType ty
    if let some ty := h.declared e then return fixedType ty
    if let some (_,role) := h.calls.byteField? (m := Id) h.declaredStorage? parent field then
      if edit then return ⟨(role.view? true).map Core.Ty.spelling,.typed⟩
      return fixedType role.spelling
    if edit then return ⟨none,.typed⟩
    let v ← h.inspect none parent
    let ty := v.spelling?.bind fun t => h.calls.byteFieldType? t field <|> (h.shapes.project t [field.text]).toOption
    return ⟨h.projectedType? expected ty,.typed⟩
  | e@(.unary op x) => do
    if negativeAtom e then return ⟨none,.signed⟩
    if op.text == "!" then return fixedType "bool"
    unless arithmeticInput e do
      let place := if op.text == "&" then .unary op (Expressions.storedReceiver x) else e
      return ⟨h.declared place,.typed⟩
    let item ← h.inspect none x
    let t := item.spelling?.map (h.shapes.numberType h.calls.storageType?)
    return {item with spelling? := if op.text == "-" then t.map arithmeticType else t}
  | e@(.binary op x y) => do
    if predicateSyntax e then return fixedType "bool"
    unless arithmeticOperator op.text do return ⟨none,.typed⟩
    let number := h.shapes.numberType h.calls.storageType?
    Expr.foldInfix arithmeticOperator op x y (fun arg _ => h.inspect none arg) fun op x y left right => do
      let a := left.spelling?.map number
      if (IntegerOp.shift? op.text).isSome then return ⟨a.map arithmeticType,left.kind⟩
      let right ← right
      let b := right.spelling?.map number
      let ty := (a <|> b).map fun t => h.binaryScalar op.text x y (a.getD t) (b.getD t)
      return ⟨ty,left.kind.join right.kind⟩
  | e@(.index parent ..) => do
    if let some ty := h.declared e then return fixedType ty
    let v ← h.inspect none parent
    let ty := v.spelling?.bind fun t => (h.calls.indexedElement? h.shapes t).map Prod.snd
    return ⟨h.projectedType? expected ty,.typed⟩
  | .call t xs@⟨args⟩ =>
    if t.text == "." && expected.isNone then pure ⟨none,.contextual⟩
    else h.writtenCall t xs expected <| h.writtenInput? t args expected fun context x => h.inspect context x.val
  | e => pure ⟨h.declared e,.typed⟩
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

private abbrev OperandContext.aliasInput? (expected : Option String) (e : Expr) :=
  OperandType.spelling? <$> h.inspect expected e

private def fixedPlace : Expr → Bool
  | .name t => !t.isBase10
  | .field .. | .index .. => true
  | _ => false

private def OperandContext.evidence (e : Expr) : m Evidence := do
  if fixedPlace e then return .typed
  if let .call {text := "if word", ..} ⟨[_,a,b]⟩ := e then
    if fixedPlace a || fixedPlace b then return .typed
  return (← h.inspect none e).kind

private def contextualOperand : Expr → Bool
  | .call t args => Id.run do
    if t.text == "." then return true
    for x in args do if contextualOperand x then return true
    return false
  | .unary _ x => contextualOperand x
  | .binary _ x y => contextualOperand y || contextualOperand x
  | _ => false

/-- Integral literal defaults cannot supply a missing constructor type. -/
def OperandContext.unresolved? (xs : List Expr) : m (Option Expr) := do
  if xs.any fixedPlace || !xs.any contextualOperand then return none
  let mut first := none
  for e in xs do
    match ← h.evidence e with
    | .typed | .floating => return none
    | .contextual => first := first <|> some e
    | _ => pure ()
  return first

/-- An ordinary call accepts an expected result type directly. A
    compound expression needs a receiving place to carry that width. -/
def resultCall : Expr → Bool
  | .call t _ =>
    t.text != "if word" && !t.isIntrinsic && !t.isConstructor
  | _ => false

private def fixedHead : Expr → Bool
  | .binary _ a _ | .unary _ a => fixedHead a
  | e => fixedPlace e || (e matches .boolean ..)

structure OperandWidth where
  kind : Evidence
  literalData : Bool

private def OperandContext.width (e : Expr) : m OperandWidth := do
  if fixedHead e then return ⟨.typed,false⟩
  if let some signed := literalSign? e then return ⟨if signed then .signed else .digits,true⟩
  return ⟨← h.evidence e,false⟩

private def Evidence.takesFloat (k : Evidence) := k matches .floating | .contextual
private def Evidence.integer (k : Evidence) := k matches .signed | .digits | .contextual

private def Evidence.width (k : Evidence) := if k matches .signed then "i64" else "word"

private def OperandWidth.needsLoanType (w : OperandWidth) := !w.literalData && !(w.kind matches .typed)

private def selectionPrefix : Expr → Bool
  | .binary op .. => extremum op.text
  | _ => false

private def OperandWidth.floatContext (w : OperandWidth) (e : Expr) :=
  w.kind.takesFloat || (decimalAtom? e).isSome ||
    (w.kind.integer && ((e matches .call ..) || selectionPrefix e))

/-- Select a slot type and an expected result. An open scalar producer
    computes the value before the callee borrows its temporary. -/
@[inline] def OperandContext.inputReceiver (c : Callable) (e : Expr) (f : Source.Formal)
    (hint : Option String) : m (Option String × Option String) := do
  let ty := c.inputType? h.calls h.shapes e f hint
  let choice := e matches .call {text := "if word", ..} _
  if arithmeticInput e || (e matches .call ..) then
    if let some target := ty <|> hint then
      let loan := h.scalarLoan? target
      if choice && h.shapes.isWord (loan.getD target) then return (some "word",hint)
      if let some scalar := loan then
        if (← h.width e).needsLoanType then
          if arithmeticInput e || choice then return (some scalar,hint)
          if h.shapes.fixedInteger scalar || (h.shapes.floatName? scalar).isSome then
            return (some scalar,some scalar)
  return (ty,hint)

/-- A scalar slot preserves the width and written arguments of a
    computed operand. A call can accept the result hint directly. -/
@[inline] def OperandContext.needsInputSlot (e : Expr) (ty : String) : m Bool := do
  let some carrier := h.shapes.scalar? ty | return false
  if carrier == .boolean || h.shapes.integerCarrier carrier false then return !(e matches .name _)
  if arithmeticInput e && h.calls.erasesArguments && h.calls.hasArguments ty then return true
  if carrier == .word || resultCall e then return false
  return (← h.width e).floatContext e

/-- A fixed first operand settles every prefix. Otherwise compute the
    literal form and type evidence once in source order for each prefix. -/
def infixWidths (e : Expr) (context : m (OperandContext m)) : m (List OperandWidth) := do
  let .binary op x y := e | return []
  if fixedHead x then return []
  let h ← context
  let seed := fun a => do
    let w ← h.width a
    return if w.kind matches .typed then [] else [w]
  Expr.foldInfix arithmeticOperator op x y (fun a _ => seed a) fun t _ b prev _ => do
    let left :: _ := prev | return []
    if (left.kind matches .typed) || (IntegerOp.shift? t.text).isSome then return left :: prev
    let r ← h.width b
    return ⟨left.kind.join r.kind,left.literalData && r.literalData⟩ :: prev

/-- A call may spell the literal default with an applied alias such as Same<word>. -/
private def OperandContext.defaultInteger (ty : String) :=
  ty == "word" || ty == "i64" || (ty.back == '>' &&
    (h.shapes.scalar? ty).any fun t => t == .word || t == .integer (.structural (.full ⟨true,.u64⟩)))

/-- A float target can receive a bare decimal or floating arithmetic whose
    precision is still open. Integer subexpressions keep their own domain. -/
@[inline] def OperandContext.untypedFloat (e : Expr) : m Bool := do
  return (decimalAtom? e).isSome || (← h.evidence e).takesFloat

def OperandContext.untypedInteger (e : Expr) : m Bool := do
  return (← h.width e).kind.integer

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
  if h.defaultInteger ty then
    if (← h.width other).kind.integer then return (← target) <|> some ty
  return some ty

private def OperandContext.integerWidth? (w : OperandWidth)
    (other : Expr) (peer : String) (target : Option String) : m (Option String) := do
  if h.shapes.boolean peer then
    return target.filter h.shapes.isInteger <|> some w.kind.width
  let accept := if w.literalData then h.shapes.fixedInteger else h.shapes.isInteger
  let fixed := (some peer).filter accept
  if target == some peer || !h.defaultInteger peer || (w.literalData && target.isNone) then return fixed
  let k := (← h.width other).kind
  if w.literalData then return if k.integer then target.filter accept else fixed
  if k matches .typed then return fixed
  return target.filter accept <|> some (w.kind.join k).width

/-- An open operand can receive its peer's integer width or floating
    precision. A floating result supplies precision to floating arithmetic. -/
def OperandContext.peerType? (e other : Expr)
    (peer : m String) (target : m (Option String)) (width : Option OperandWidth := none) : m (Option String) := do
  let w ← width.elim (h.width e) pure
  if w.kind matches .typed then return none
  let dst ← target
  let fp := dst.bind h.shapes.floatName?
  if w.kind.takesFloat && fp.isSome then return fp
  let y ← peer
  if w.floatContext e then
    if let some ty := h.shapes.floatName? y then return fp <|> some ty
    if fp.isSome then
      if (← h.width other).kind.takesFloat then return fp
  if w.kind.integer && !integerAtom e then return ← h.integerWidth? w other y dst
  return none

/-- Collect right operands of one numeric width, innermost stage first.
    A terminal literal can inherit its peer's width. An interior literal
    can supply shift data, so its default word width must agree. -/
def OperandContext.scalarTail? (lhs rhs : Expr) (receiver : Option String)
    (name : Token → α) (literal : Token → Nat → α) : Option (α × List (Token × α)) := do
  let (ty,_) ← atom "word" lhs
  guard (receiver.getD ty == ty && h.shapes.isScalar ty && !h.shapes.boolean ty)
  walk ty rhs []
where
  atom (width : String) : Expr → Option (String × α)
    | e@(.name n) => do return (← h.declared e,name n)
    | .literal n v => if v <= wordMax then some (width,literal n v) else none
    | _ => none
  walk (ty : String) (e : Expr) (pending : List (Token × α)) : Option (α × List (Token × α)) :=
    match e with
    | .binary t a b => do
      guard (arithmeticOperator t.text)
      let (width,x) ← atom "word" a
      guard (width == ty)
      walk ty b ((t,x)::pending)
    | _ => do
      let (width,y) ← atom ty e
      guard (width == ty)
      return (y,pending)

private def OperandContext.integerContext?
    (a b : Expr) (x y : String) (target : Option String := none) : m (Option String) := do
  for (e, other, ty, peer) in [(a,b,x,y), (b,a,y,x)] do
    if h.defaultInteger ty then
      let w ← h.width e
      if !w.literalData && w.kind.integer then return ← h.integerWidth? w other peer target
  return none

def OperandContext.selection?
    (a b : Expr) (left right : m String) (target : Option String := none)
    (ready : Option (String × String) := none) : m (Option String) := do
  if let some ty := target.bind h.shapes.floatName? then return some ty
  -- A selection has a fixed width. Arithmetic can still widen at this boundary.
  let (a,x) ← match ready with
    | some (name,ty) =>
      if selectionPrefix a then pure (Expr.name (a.site.token name), ty)
      else if ty == "word" then pure (a, ty) else pure (a, ← left)
    | none => pure (a, ← left)
  let y ← right
  if let some ty ← h.integerContext? a b x y target then return (some ty).filter h.shapes.fixedInteger
  return h.shapes.selectionType? a b x y target

@[inline] def OperandContext.infixReceiver (width : OperandWidth) (op : Token) (lhs rhs : Expr)
    (left right : m String) (target : m (Option String))
    (expected : Option String) : m (Option String) := do
  if extremum op.text then
    let receiver := (← target) <|> expected
    if selectionPrefix lhs then
      if let some ty := receiver.bind h.shapes.floatName? then return some ty
      let y ← right
      if (h.shapes.floatName? y).isSome then return h.shapes.floatPair? (← left) y
    else
      if width.kind matches .typed then return none
      if width.kind.integer && receiver.any h.shapes.fixedInteger then
        if (← h.width rhs).kind.integer then return receiver
      let some ty ← h.selection? lhs rhs left right receiver | return none
      if (h.shapes.floatName? ty).isSome then return if width.kind.takesFloat then some ty else none
      return ← h.peerType? lhs rhs right (pure (some ty)) width
  if (IntegerOp.shift? op.text).isSome then
    if width.kind.integer then
      if let some ty := (← target).filter h.shapes.fixedInteger then return some ty
    return ← h.peerType? lhs lhs left target width
  h.peerType? lhs rhs right target width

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

def OperandContext.choiceType (a b : Expr) (left right : m String) (held : Option Core.Ty) : m String := do
  if let some ty := held then
    if h.calls.aliases.isEmpty then return ty.spelling
    return h.calls.heldSpelling (← left) ty
  -- An individual arm can need an erased argument from its peer.
  -- Match the two before asking either for an ordinary type.
  let candidate := fun (e peer : Expr) =>
    (e matches .call ..) && !(h.declared peer).any h.shapes.isScalar
  if candidate a b || candidate b a then
    let x ← h.inspect (some openArgument) a
    unless x.spelling?.any h.shapes.isScalar do
      let first := fun (ctx : Option String) => if ctx.isNone then pure x else h.inspect ctx a
      let second := fun ctx => h.inspect (ctx <|> some openArgument) b
      if let some ty := (← h.writtenChoice a b first second).spelling? then
        let ty ← if openFields ty then do
            if contextualOperand a then pure (h.calls.fillPeer ty (← right))
            else if contextualOperand b then pure (h.calls.fillPeer ty (← left))
            else pure (h.calls.fillPeer ty (← left) [← right])
          else pure ty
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

private def Peers.defaults (p : Peers α) := p.floats ++ p.signed ++ p.literals

variable {α : Type} (h : OperandHints m α)

def OperandHints.floatInputType (args : List α) : m String := do
  let source := h.toOperandContext
  let item ← source.floatOperands args fun x => do
    let arg := h.term x
    if (← source.width arg).floatContext arg then return ⟨none,.floating⟩
    return fixedType (← h.ordinary x)
  return item.spelling?.getD "f64"

private def OperandHints.addPeer (p : Peers β) (x : α) (v : β) : m (Peers β) := do
  match ← h.toOperandContext.evidence (h.term x) with
  | .typed => return {p with typed := p.typed.push v}
  | .floating => return {p with floats := p.floats.push v}
  | .signed => return {p with signed := p.signed.push v}
  | .digits | .contextual => return {p with literals := p.literals.push v}

variable [MonadLiftT (Except String) m]

private def OperandHints.typedPeer? (x : α) : m (Option String) := do
  let e := h.term x
  if let some t := h.declared e then return some t
  let item ← h.toOperandContext.inspect none e
  unless item.kind matches .typed do return none
  if let some t := item.spelling? then
    if !openFields t && h.shapes.isScalar t then return some t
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
  for (p,peers) in s.peerGroups c inputs do
    unless peers matches _ :: _ :: _ do continue
    unless peers.all (·.2.isSome) do continue
    if let some w ← s.scalarPeers shapes p peers (fun (_,ty) => pure ty.join) then
      for (f,_) in w.promoted do hints := hints.insert f.name w.ty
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

private def residentLoan (t : Token) : Bool :=
  t.isIntrinsic && (ResidentRead.ofName? t.text matches some .loan)

/-- A scalar receiver reads through a place or a loan of a resident. -/
def scalarPlaceRead : Expr → Bool
  | .name .. | .field .. | .index .. | .unary {text := "&", ..} _ => true
  | .call t _ => residentLoan t
  | _ => false

private def OperandContext.lendsResult (h : OperandContext m) :
    Expr → m Bool
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => do
    if ← h.lendsResult a then return ← h.lendsResult b
    return false
  | .unary {text := "&", ..} _ => pure true
  | e@(.call t ⟨args⟩) => do
    if residentLoan t then return true
    unless resultCall e do return false
    let some (c,_) ← h.lexicalCallee? t args | return false
    let [out] := c.successResults | return false
    return (out.type.bind (h.calls.formalType? c) matches some (.ref _))
  | _ => pure false

/-- A scalar can have fixed storage even while its type arguments are
    open. Keep a matching spelling and lend or widen at that precision. -/
private def OperandHints.scalarInput? (c : Callable) (f : Source.Formal) (x : α) : m (Option String) := do
  let e := h.term x
  let some formal := h.calls.readType? c f | return none
  if let .unary op _ := e then
    unless arithmeticInput e || (op.text == "&" && formal.isScalar) do return none
  let arith := arithmeticInput e && h.calls.erasesArguments
  let computed := e matches .call .. | .field .. | .index ..
  if let .ref t := formal then
    if (arith && scalarRead t) || (computed && t.isScalar && h.calls.erasesArguments) then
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
    family. Match its arguments in input order. If there are only
    literal defaults, the same scan rules out a typed scalar peer. -/
private def OperandHints.aggregatePeer (peers : List β) (operand : β → α)
    (destination : Option String := none) : m OperandType := do
  let scalar : OperandType := ⟨none,.typed⟩
  let source := h.toOperandContext
  let term := h.term ∘ operand
  let place := peers.findSome? (h.declared ∘ term)
  if place.any h.shapes.isScalar then return scalar
  let mut family := place.filter source.aggregate <|> destination
  if family.isNone && (peers matches _ :: _ :: _) then
    let (rows,kind) ← source.writtenTypes peers (fun _ => some "")
      (ordinary := some (h.ordinary ∘ operand)) fun target x => do
        let e := term x
        if computedInput e && !arithmeticInput e then
          return ← source.inspect (target <|> some openArgument) e
        return scalar
    if rows.isEmpty then return ⟨none,kind⟩
    if let some (_,ty) := rows.find? (fun (_,t) => openFields t || source.aggregate t) then
      if !openFields ty then return fixedType ty
      -- Use the strongest literal or an operand that names its family.
      let mut defaults := {}
      for x in peers do defaults ← h.addPeer defaults (operand x) x
      let some x ← if let some x := defaults.floats[0]? <|> defaults.signed[0]? then pure (some x)
        else peers.findM? fun x => do return (← source.aliasInput? (some openArgument) (term x)).isSome
        | return scalar
      family := (some (h.calls.fillPeer ty (← h.ordinary (operand x)))).filter source.aggregate
  let some target := family | return scalar
  if h.calls.erasesArguments then
    for x in peers do
      if (h.declared (term x)).isSome then break
      let some ty ← source.aliasInput? (some target) (term x) | continue
      let ty := h.calls.fillPeer ty target
      if h.calls.hasArguments ty && h.calls.inlineResult ty target then return fixedType ty
  return fixedType target

private def OperandHints.scalarInputs (c : Callable) (param : String) (inputs peers : List (Source.Formal × α))
    (hints : Std.HashMap String String := {}) (destination : Option String := none) : m (Option (PeerWidth (Source.Formal × α))) := do
  let peer ← h.aggregatePeer peers Prod.snd destination
  if let some ty := peer.spelling? then
    unless peers.all (fun (f,_) => f.type.bind (h.calls.peerParameter? c) == some param) do return none
    return some ⟨ty,peers,[]⟩
  if hints.isEmpty && !(peer.kind matches .typed) then return none
  let floating := c.declaredBounds.contains (.floating,param)
  if floating then
    unless h.calls.aliasScope.any (·.erasesFloat.get) do return none
    -- Let the typed producers supply precision before decimal defaults.
    if inputs.length == peers.length && hints.isEmpty &&
        peers.all (fun (_,x) => (h.declared (h.term x)).isNone) then return none
  unless peers.all (fun (f,_) => c.mode f matches .read | .value) do return none
  h.calls.scalarPeers h.shapes param peers (floating := floating) fun (f,x) =>
    if let some ty := hints[f.name]? then pure (some ty) else h.typedPeer? x

/-- An alias can carry arguments that later field and element
    projections use even when its representation omits them. -/
private def Callables.writtenValue? (s : Callables) (ty : String) (t : Core.Ty) : Option Core.Ty := do
  guard (!s.aliases.isEmpty && s.hasArguments ty && (t.isScalar || (t matches .array .. | .named .. | .var _)))
  s.writtenType? ty

private def OperandHints.commonTypes (param : String) (values : List α) (floating := false) : m (List String) := do
  let mut typed := []
  if values matches _ :: _ :: _ then
    let literals := values.foldlM (fun signed x => (literalSign? (h.term x)).map (· || signed)) false
    if let some signed := literals then return [if signed then "i64" else "word"]
    let peer ← h.aggregatePeer values id
    if let some t := peer.spelling? then return [t]
    if peer.kind matches .typed then
      -- These queries can descend through another call. Keep their
      -- answers even when no integer promotion applies.
      typed ← values.filterMapM h.typedPeer?
      if let some w ← h.calls.scalarPeers h.shapes param typed (pure ∘ some) floating then return [w.ty]
  let known := values.filterMap (h.declared ∘ h.term)
  unless known.isEmpty do return known
  unless typed.isEmpty do return typed
  if let [x] := values then return [← h.ordinary x]
  let mut p := {}
  for x in values do p ← h.addPeer p x x
  let peers := [p.typed,p.floats,p.signed,p.literals].find? (!·.isEmpty)
  (peers.getD #[]).toList.mapM h.ordinary

/-- A known place or computed value supplies the type of the other
    elements. Shared octet views make a local table of byte descriptors. -/
def OperandHints.arrayType (values : List α) : m String := do
  let h := h.valuePeers
  if (← h.toOperandContext.unresolved? (values.map h.term)).isSome then
    liftM (.error ".(...) needs an expected array element type" : Except String Unit)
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
  for (param,peers) in h.calls.peerGroups c inputs do
    let some (first,_) := peers.head? | continue
    let destination := outputs.findSome? fun (f,t) =>
      if f.type == some param then t.filter h.calls.aggregateInput else none
    let some width ← typed.scalarInputs c param inputs peers hints destination | continue
    known := known.push (first,width.ty)
    if h.calls.erasesArguments then
      for ((f,x),t) in width.observed do
        if computedInput (h.term x) && h.calls.hasArguments t then
          hints := hints.insert f.name t
    for (f,_) in width.promoted do hints := hints.insert f.name width.ty
  if known.size == c.typeParams.length then return hints
  let contextual := inputs.any fun (f,x) => c.needsContext f (h.term x) &&
    !hints.contains f.name && (c.inputHint f).isNone
  let slots := inputs.filter (fun (f,_) => f.type.any (appliedParameter c.typeParams))
  let structured := !slots.isEmpty
  unless structured || contextual do return hints
  -- If all structural peers have fixed places, their storage already
  -- supplies the context of a computed scalar. Don't descend twice.
  let computed := slots.any (fun (_,x) => (h.declared (h.term x)).isNone)
  -- An open field cannot widen a word or a float. Inspect it only
  -- for parameters whose storage or written application can change.
  let pending := if computed && !h.calls.erasesArguments then
    inputs.foldl (fun ps (f,x) =>
      match f.type, (h.declared (h.term x)).bind h.shapes.scalar? with
      | some p, some .word | some p, some (.fp _) => ps.erase p
      | _, _ => ps) c.typeParams
    else c.typeParams
  for (f,x) in inputs do
    if let some ty := hints[f.name]? <|> h.declared (h.term x) then known := known.push (f,ty)
    else if (h.term x matches .window .. | .unary {text := "edit", ..} (.window ..)) &&
        f.type.any (appliedParameter c.typeParams) then
      -- An editable subrange of an exclusive slice grants another
      -- child to the callee. It cannot open a standalone mutable view.
      let child := if let .unary _ (.window parent ..) := h.term x then
        (h.declared parent).filter fun ty => ((h.calls.storageType? ty).bind Core.ExclusiveSlices.element?).isSome
        else none
      known := known.push (f, ← child.elim (h.ordinary x) pure)
    else if structured && (computed || !c.needsContext f (h.term x)) &&
        f.type.any (needsTypeArgument pending) then
      -- Match written inputs in declaration order before applying defaults.
      if let some ty ← h.toOperandContext.aliasInput? f.type (h.term x) then
        -- A whole argument needs all its fields. Expansion could
        -- erase an open field before a complete referent supplies it.
        unless openFields ty && (f.type.bind (h.calls.peerParameter? c)).isSome do
          known := known.push (f,ty)
  let (ordered,wider) := if structured then h.toOperandContext.storedPeers c known else (known,[])
  known := ordered
  unless contextual || !wider.isEmpty do return hints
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
    let promote := wider.contains f.name
    if promote || (!hints.contains f.name && resolved.needsContext f (h.term x)) then
      let ty := f.type.map (TypeNames.substitute bindings)
      let slot := {f with type := ty}
      let hint := if promote then ty else resolved.inputType? h.calls h.shapes (h.term x) slot (resolved.inputHint slot)
      let some target := hint | continue
      -- A fixed field or loan supplies storage. Keep the producer's
      -- matching application for inference in declaration order.
      let written? ← if structured && !computed && h.calls.erasesArguments then
          h.toOperandContext.aliasInput? f.type (h.term x) else pure none
      let matched := written?.filter fun t => h.calls.hasArguments t && h.calls.inlineResult t target
      hints := hints.insert f.name (matched.getD target)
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
    else
      let ty ← source.ordinary x
      -- A sole input has no competing defaults or destination.
      if inputs matches [_] then return (#[(f,ty)],#[])
      peers ← h.addPeer peers x (f,ty)
  let selected := h.toOperandContext.writtenPeers proc peers.typed
  return (selected,peers.defaults)

/-- Fields fix scalar storage, then supply their written arguments
    in declaration order. Literal defaults fill the remaining parameters. -/
private def NamedConstructor.infer (c : NamedConstructor) (h : OperandHints m α)
    (fields : List (String × String)) (values : List α) : m (List Core.Ty) := do
  let proc := c.signature h.calls fields
  for (p,peers) in h.calls.peerGroups proc (proc.inputs.zip values) do
    if (← h.toOperandContext.unresolved? (peers.map (h.term ∘ Prod.snd))).isSome then
      liftM (.error s!".(...) needs an expected type for '{p}' in '{c.spelling}'" : Except String Unit)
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
  let fields := hints.shapes.fieldTypes c.shape ty bindings fields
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
    Core derives a loan's lenders from the actual inputs.
    A scoped product must already name the caller's view slots. -/
@[inline] private def OperandHints.resultHint? (place : String → String) (capture? : String → Option String) (result : Option String)
    (inputs : m (List (Source.Formal × α))) : m (Option String) := do
  let some ty := result | return none
  unless ty.contains '@' do return some ty
  if (h.calls.storageType? ty).any Core.Ty.isLoan then return some (unanchored ty)
  let actuals ← inputs
  return some (reanchor ty fun name => Id.run do
    let some (_,x) := actuals.find? (fun (f,_) => f.name == name) | return (capture? name).getD name
    return inputAnchor place (h.term x) name)

/-- Inspect a producer's result before evaluating its operands.
    Contextual literals can take their type from a later operand. -/
def OperandHints.producedType? (place : String → String) (capture? : String → Option String)
    (c : Callable) (arguments : m (List α)) : m (Option String) := do
  if c.typeParams.isEmpty then
    return ← h.resultHint? place capture? c.onlyResult? (do return c.inputs.zip (← arguments))
  let values ← arguments
  let inputs := c.inputs.zip values
  if let some p := c.onlyResult? then
    if c.frame.member.isNone && c.typeParams.contains p then
      let peers := inputs.filter (fun (f,_) => f.type.any (needsTypeArgument [p]))
      if peers.all (fun (f,_) => f.type == some p && (c.mode f matches .read | .value)) then
        let types ← h.valuePeers.commonTypes p (peers.map Prod.snd) (c.declaredBounds.contains (.floating,p))
        if let t :: _ := types then return some (unanchored t)
  let (typed,defaults) ← h.arguments c values
  h.resultHint? place capture? (h.calls.inferredResult? c typed defaults) (pure inputs)

end Vive.Surface.Frame
