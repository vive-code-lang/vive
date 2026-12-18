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
  writtenCall : Token → Array Expr → WrittenQuery → m OperandType → m OperandType
  valueType? : Option (Expr → m String) := none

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
  guard (c.mode f matches .read | .value | .frame)
  f.type.bind (s.formalType? c)

private def NamedConstructor.spelling (c : NamedConstructor) :=
  (c.written? <|> c.tag).getD ".(...)"

/-- A reference choice keeps the first arm's type spelling. A value
    choice reads each scalar referent at its own type. -/
private def OperandContext.valueArms? (x y : String) : Option (String × String) := do
  let left := h.scalarLoan? x
  let right := h.scalarLoan? y
  if let (some l, some r) := (left, right) then
    guard (!h.calls.inlineResult l r)
  return (left.getD x,right.getD y)

/-- Choose the common scalar storage. A pair of loans may need a fresh descriptor. -/
private def OperandContext.scalarChoice (a b : Expr) (x y : String) : String := Id.run do
  if x == y then return x
  let sx := h.shapes.scalar? x
  let sy := h.shapes.scalar? y
  if sx.isNone && sy.isNone then
    if h.calls.storageType? x == some (.slice .octet) then
      if let some ty := (h.calls.storageType? y).filter Core.Ty.readsOctets then
        return h.calls.spelling ty
    if h.calls.parameters.contains x && h.calls.storageType? y == some (.var x) then return y
    return x
  let left := h.shapes.resolvedNumberType h.calls.storageType? x sx
  let right := h.shapes.resolvedNumberType h.calls.storageType? y sy
  if left == "bool" && right == "bool" then return "bool"
  return (h.shapes.selectionType? a b left right).getD "word"

@[inline] private def OperandContext.binaryScalar (op : String) (a b : Expr) (x y : String)
    (mixed := true) : String :=
  if op == "^" && h.shapes.boolean x && h.shapes.boolean y then "bool"
  else h.shapes.operandType a b x y (mixed && commonArithmetic op)

private def Callables.peerParameter? (s : Callables) (c : Callable) (raw : String) : Option String := do
  if c.typeParams.contains raw then return raw
  guard (!s.aliases.isEmpty && raw.back == '>')
  let .var p ← s.formalType? c raw | none
  return p

/-- A parameter used inside a structured input needs structural inference.
    Group the remaining operands by their complete parameter type. -/
private def Callables.peerGroups (s : Callables) (c : Callable)
    (inputs : List (Source.Formal × α)) (resolve := s.formalType? c) : List (String × List (Source.Formal × α)) := Id.run do
  if c.frame.member.isSome then return []
  let params := c.typeParams
  let some (first,_) := inputs.head? | return []
  if inputs.all (fun (f,_) => f.type == first.type) then
    let some raw := first.type | return []
    if params.contains raw then return [(raw,inputs)]
    let some (.var p) := resolve raw | return []
    return if params.contains p then [(p,inputs)] else []
  let mut groups := Std.HashMap.ofList (params.map fun p => (p,[]))
  for pair in inputs do
    let some ty := pair.1.type | continue
    let some t := if groups.contains ty then some (.var ty) else resolve ty | return []
    if let .var p := t then
      if let some peers := groups[p]? then groups := groups.insert p (pair :: peers)
    else
      for (p,_) in Core.TypeGrowth.variables t do groups := groups.erase p
  return params.filterMap fun p => groups[p]?.map fun peers => (p,peers.reverse)

private structure PeerWidth (α : Type) where
  ty : String
  promoted : List α

/-- Keep a known floating precision or a Boolean group. Integer
    ranges may share a wider third peer. -/
@[specialize] private def Callables.scalarPeers [MonadLiftT (Except String) m]
    (s : Callables) (shapes : RecordShapes) (param : String) (peers : List β)
    (typeOf : β → m (Option String)) (floating := false) : m (Option (PeerWidth β)) := do
  let mut selected : Option (String × Core.Ty) := none
  let mut shared := true
  let mut types := []
  let mut hints := []
  for peer in peers do
    let some ty ← typeOf peer | hints := peer :: hints; continue
    types := (peer,ty) :: types
    if selected.any (·.1 == ty) then continue
    let some carrier := shapes.scalar? ty | return none
    -- A Boolean can join an integer group without choosing a width.
    unless shapes.integerCarrier carrier || (carrier matches .boolean | .fp _) do return none
    if floating && !(carrier matches .fp _) then return none
    let some (_,old) := selected | selected := some (ty,carrier); continue
    if old != carrier && ((old matches .fp _) || (carrier matches .fp _)) then return none
    let fit := scalarFit old carrier false
    shared := shared && (fit matches .identity)
    if fit matches .wider _ then selected := some (ty,carrier)
  let some (t,kind) := selected | return none
  if shared then return some ⟨t,if kind matches .boolean then [] else hints⟩
  for (peer,ty) in types do
    if ty == t then continue
    match shapes.integerFit (some ty) (some t) with
    | .identity => pure ()
    | .wider _ => hints := peer :: hints
    | .checked =>
      let name := s.nominals.visible
      liftM (.error s!"'{param}' matches both '{name t}' and '{name ty}'. Convert the operands to one integer type." : Except String Unit)
  return some ⟨t,hints⟩

/-- A scalar can fix an open field or widen to storage already supplied
    by a field, element or loan. -/
private def OperandContext.storedPeers (c : Callable) (inputs : TypeEvidence)
    (resolve := h.calls.formalType? c) : TypeEvidence × List String := Id.run do
  let scalars := inputs.filterMap fun (f,ty) => do
    let t ← h.shapes.scalar? ty
    let raw ← f.type
    let .var p ← resolve raw | none
    return (f,p,ty,t)
  if scalars.isEmpty || scalars.size == inputs.size then return (inputs,[])
  let mut widths := scalars.toList.map fun (_,p,_,t) => (p,t)
  let widen := fun (bs : Core.TypeBindings.Env) p t =>
    if (bs.lookup p).any (fun old => (scalarFit old t false).promotion?.isSome) then (p,t) :: bs else bs
  for (f,ty) in inputs do
    let some raw := f.type.filter (appliedParameter c.typeParams) | continue
    let some formal := resolve raw | continue
    let some actual := h.calls.storageType? ty | continue
    widths := Core.TypeBindings.gather (m := Id) widen widths formal.referent actual.referent
  let mut first := #[]
  let mut wider := []
  for (f,p,ty,t) in scalars do
    let u := (widths.lookup p).getD t
    let spell := if t == u then ty else h.calls.spelling u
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
  let family := if typeParams.contains c.family then Core.TypeExpr.nominalPrefix ++ c.family else c.family
  let result := calls.spelling (.named family (typeParams.map .var))
  let out := Source.Field.slot {name := anonymousResult, type := some result, live := false}
  let roles := (constructorCall? c.shape.constructorDefaults).getD {}
  let frame := { (default : Source.Signature) with entry := inputs ++ [out], logical := some {roles with success := [anonymousResult]}}
  { (default : Callable) with typeParams,frame}

private def Callable.onlyResult? (c : Callable) : Option String := do
  let [out] := c.successResults | none
  out.type <|> c.frame.resultType out.name

private abbrev Callables.substitution? (s : Callables) (c : Callable)
    (inputs defaults : TypeEvidence) (lexical := false) :=
  let params := if lexical then openArgument :: s.parameters else s.parameters
  (c.inferArguments inputs defaults s.associated s.captured params s.aliasScope).toOption

private def Callables.inferredResult? (s : Callables) (c : Callable)
    (inputs defaults : TypeEvidence) (lexical := false) : Option String := do
  let (resolved,args) ← s.substitution? c inputs defaults (lexical := lexical)
  let ty ← resolved.onlyResult?
  if lexical then guard (resolved.typeParams.isEmpty || !args.isEmpty)
  else guard (!needsTypeArgument resolved.typeParams (unanchored ty))
  let missing := if lexical then resolved.typeParams.map fun p => (p,openArgument) else []
  return TypeNames.substitute (args ++ missing) ty

private def OperandContext.writtenSource? (t : Token) (args : List Expr)
    (expected : Option String) (defaults : Bool) : m (Option (OperandType ⊕ (Callable × Option Expr))) := do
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
    if !defaults && args.all (· matches .literal ..) then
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

private def openFields (ty : String) :=
  ty.contains '#' && (ty.splitOn openArgument).length > 1

private def Callables.receiving? (s : Callables) (c : Callable) (f out : Source.Formal)
    (e : Expr) (expected : Option String) : Option String := do
  guard !(e matches .name .. | .literal ..)
  let decl ← f.type
  let some target := expected | return decl
  if f.type == out.type || (target == openArgument && c.typeParams.contains decl) then return target
  if expected == out.type then return decl
  let args := if target == openArgument then [] else
    ((s.substitution? c #[(out,target)] #[] (lexical := true)).map (·.2)).getD []
  let missing := if openFields target then c.typeParams.map (·,openArgument) else []
  return TypeNames.substitute (args ++ missing) decl

/-- Match each open field independently, even when an alias reorders
    the fields. Apply the bindings to the original declaration. -/
private def Callables.fillPeer (s : Callables) (actual target : String) (others : List String := []) : String := Id.run do
  if !actual.contains '#' || (actual == target && others.isEmpty) then return actual
  let head :: next :: rest := actual.splitOn openArgument | return actual
  let fields := next :: rest
  let names := fields.mapIdx fun i _ => openArgument ++ toString i
  let raw := head ++ String.join (names.zipWith (· ++ ·) fields)
  let formal : Source.Formal := {name := "", type := some raw, live := false}
  let c := { (default : Callable) with typeParams := names }
  let bindings := fun ty =>
    ((s.substitution? c #[(formal,ty)] #[] (lexical := true)).map (·.2)).getD []
  let args := if others.isEmpty then bindings target else
    let rank := fun (ty : String) => if ty == "word" then 0 else if ty == "i64" then 1 else 2
    ((target :: others).flatMap bindings).mergeSort (fun a b => rank a.2 >= rank b.2)
  if args.isEmpty then return actual
  let remaining := names.map (·,openArgument)
  return TypeNames.substitute (args ++ remaining) raw

private def Callables.occurrences (s : Callables) (c : Callable) (f : Source.Formal)
    (actual : String) (resolve := s.formalType? c) : List (String × String) := Id.run do
  let some formal := f.type.bind resolve | return []
  let source := {s with parameters := openArgument :: s.parameters}
  let some item := source.storageType? actual | return []
  let args := Core.TypeBindings.gather (m := Id) (fun bs p t => (p,t) :: bs) [] formal item
  return args.reverse.map fun (p,t) => (p,s.spelling t)

private def parameterEvidence (p ty : String) : Source.Formal × String :=
  ({name := "", type := some p, live := false},ty)

private def repeatedInput (ty : Core.Ty) : Bool :=
  !decide ((Core.TypeGrowth.variables ty).map Prod.fst).Nodup

private def OperandContext.aggregate (ty : String) :=
  !openFields ty && !h.shapes.isScalar ty && h.calls.aggregateInput ty

/-- Match fields on expanded types. Nominal arguments that supply
    no field storage keep their identity. -/
private def RecordShapes.commonFields (s : RecordShapes) (calls : Callables)
    (x y : Core.Ty) : Option Core.Ty := do
  if x == y || y == .var openArgument then return x
  if x == .var openArgument then return y
  match x,y with
  | .array i a,.array j b =>
    guard (i == j)
    return .array i (← s.commonFields calls a b)
  | .named n xs,.named k ys =>
    guard (n == k && xs.length == ys.length)
    let shape ← s.lookup? n
    let fields ← match shape.layout with
      | .variant cases => some (cases.toList.flatMap Prod.snd)
      | _ => shape.product.map (·.ordered)
    let c := {(default : Callable) with typeParams := shape.parameters}
    guard (xs.length == shape.parameters.length)
    let rows := shape.parameters.zip (xs.attach.zip ys)
    let args ← rows.mapM fun (p,a,b) => do
      let ty ← s.commonFields calls a.val b
      if ty == a.val || a.val == .var openArgument then return ty
      let stored := fun (f : String × String) => f.2 == p ||
        (calls.formalType? c f.2).any (fun t => t.anyTerm (· == .var p))
      return if fields.any stored then ty else a.val
    return .named n args
  | _,_ =>
    if (scalarFit x y false).promotion?.isSome then return y
    if (scalarFit y x false).promotion?.isSome then return x
    none
termination_by sizeOf x
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem a.property; simp_wf; omega

private def OperandContext.commonPeer? (x y : String) : Option String := do
  guard (x != y)
  let read := h.calls.typeScope.resolve (openArgument :: h.calls.parameters)
  let a ← (read x).toOption
  let b ← (read y).toOption
  let ty ← h.shapes.commonFields h.calls a b
  return if ty == a then x else h.calls.spelling ty

private def OperandContext.matchFields (x y : String) :=
  (h.commonPeer? x y).getD (h.calls.fillPeer x y)

private def OperandContext.collectShapes (c : Callable) (shapes : Std.HashMap String String)
    (f : Source.Formal) (ty : String) (resolve := h.calls.formalType? c) : Std.HashMap String String :=
  (h.calls.occurrences c f ty resolve).foldl (fun bs (p,u) =>
    if u == openArgument then bs else bs.alter p fun prior =>
      some (prior.elim u fun t => h.matchFields t u)) shapes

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
  let refine := fun (families : Std.HashMap String String) (types : Std.HashMap String String)
      (row : β × Option String) => do
    let (x,raw) := row
    if raw.any (!openFields ·) then return types
    let some p := parameter x | return types
    let some prior := types[p]? | return types
    let target := families[p]?.getD prior
    if raw == some target then return types
    let some t := (← query (some target) x).spelling? | return types
    return types.insert p (h.matchFields prior t)
  -- Find the nested families, then read each operand in that common
  -- context. Keep all of their widths when projecting the group.
  let families ← rows.foldlM (refine {}) targets
  let types ← rows.foldlM (refine families) families
  let typed := rows.filterMap fun (x,raw) =>
    ((parameter x).bind (fun p => types[p]?) <|> raw).map (x,·)
  return (typed,kind)
where
  group? (rows : List (β × Option String)) : Option (Std.HashMap String String) := do
    let mut targets := {}
    for (x,raw) in rows do
      let some t := raw | continue
      let some p := parameter x | continue
      if let some prior := targets[p]? then
        if t == prior then continue
        if let some ty := h.commonPeer? prior t then
          targets := targets.insert p ty
        else if openFields prior then
          targets := targets.insert p (if openFields t then h.calls.fillPeer prior t else t)
        else
          guard (!h.aggregate t || h.calls.inlineResult t prior)
      else if openFields t || h.aggregate t then targets := targets.insert p t
    return targets

/-- The first typed floating-point input fixes the precision. -/
private def OperandContext.floatOperands (args : List β) (query : β → m OperandType) : m OperandType := do
  let mut kind := Evidence.floating
  for x in args do
    let item ← query x
    unless item.kind matches .typed do continue
    kind := .typed
    let some t := item.spelling? | return ⟨none,kind⟩
    let ty := h.shapes.numberType h.calls.storageType? t
    let some fp := h.shapes.floatName? ty | continue
    return fixedType fp
  return ⟨none,kind⟩

private def OperandContext.storedType (e : Expr) (v : OperandType) : m OperandType := do
  if v.spelling?.isSome then return v
  unless v.kind matches .typed do return v
  let some lookup := h.valueType? | return v
  if let .call t args := e then
    unless t.isIntrinsic || t.text == "if word" || (← h.lexicalCallee? t args.toList).isSome do return v
    let ty ← lookup e
    unless h.shapes.isScalar ty do return v
    return fixedType ty
  return fixedType (← lookup e)

private def OperandContext.writtenInput? (t : Token) (args : List Expr) (expected : Option String) (defaults : Bool)
    (input : Option String → {x // x ∈ args} → m OperandType) : m OperandType := do
  let input := if expected.any openFields then fun ctx x => do
      let v ← input ctx x
      h.storedType x.val v
    else input
  let unknown := fun (k : Evidence) => (⟨none,k⟩ : OperandType)
  if membership t.text then return fixedType "bool"
  if t.intrinsic "static" then return unknown .floating
  if t.floatIntrinsic?.isSome then return ← h.floatOperands args.attach (input none)
  if contextualConstructor t.text then
    let elem := expected.bind fun ty => (h.calls.indexedElement? h.shapes ty).map Prod.snd
    if t.text == "[]" || elem.isSome then
      if defaults then
        if let some target := elem.filter openFields then
          if let first :: more ← args.attach.filterMapM fun x => OperandType.spelling? <$> input elem x then
            if let some item := h.calls.writtenType? (h.calls.fillPeer target first more) then
              return fixedType (h.calls.spelling (.array args.length item))
      let openElem := expected.filter (· == openArgument)
      let (rows,k) ← h.writtenTypes args.attach (fun _ => some "") fun p x => input (p <|> elem <|> openElem) x
      let mut selected := none
      for (_,raw) in rows do
        let ty := (h.scalarLoan? raw).getD raw
        if let some u := selected then
          unless h.shapes.integerFit (some u) (some ty) matches .wider _ do continue
        selected := some ty
      let some ty := selected <|> openElem | return unknown k
      let some item := h.calls.writtenType? ty | return unknown k
      return ⟨some (h.calls.spelling (.array args.length item)),k⟩
  let some source ← h.writtenSource? t args expected defaults |
    return unknown (if t.isIntrinsic then .typed else .contextual)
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
  let (rows,kind) ← h.writtenTypes relevant (fun (f,_,_) => if defaults then none else f.type.bind (h.calls.peerParameter? c))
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
  if defaults then
    if let some target := expected.filter openFields then
      let inputs := provided.toList.flatMap fun row =>
        if (row.1.type.bind (h.calls.formalType? c)).any repeatedInput then
          (h.calls.occurrences c row.1 row.2).map fun (p,u) => #[parameterEvidence p u,row]
        else [#[row]]
      if inputs matches _ :: _ :: _ then
        let types := inputs.filterMap fun evidence => h.calls.inferredResult? c evidence #[] true
        if let first :: more := types then
          let chosen := h.calls.fillPeer target first more
          if !openFields chosen then return fixedType chosen
  -- A surrounding choice or call sees this shape before the
  -- individual fields receive their final storage.
  let some (_,first) := provided[0]? | return unknown kind
  let ty := if c.frame.member.isNone && c.typeParams.contains ty && provided.all
      (fun (f,t) => f.type == out.type && t == first) then some first
    else Id.run do
      let mut peers := h.writtenPeers c provided
      if provided.any (fun (f,_) => f.type.any (appliedParameter c.typeParams)) then
        let shapes := peers.foldl (fun bs (f,u) => h.collectShapes c bs f u) {}
        let selected := c.typeParams.filterMap fun p => shapes[p]?.map (parameterEvidence p)
        peers := selected.toArray ++ peers
      return h.calls.inferredResult? c peers #[] true
  return ⟨ty,if ty.any (!openFields ·) then .typed else kind⟩

/-- Selection reads the producer's storage. An open field can refine
    its spelling once a peer has identified the complete aggregate. -/
private def OperandContext.projectedType? (expected t : Option String) : Option String := do
  let ty ← t
  unless openFields ty do return ty
  if expected.all openFields && ty != openArgument then return ty
  let peer ← expected.filter h.aggregate
  let supplied := h.calls.fillPeer ty peer
  guard (supplied != peer && h.calls.inlineResult supplied peer)
  return ty

private def Callables.heldSpelling (calls : Callables) (x : String) (ty : Core.Ty) :=
  -- A mixed writable choice constructs a fresh raw descriptor.
  if ty != .mutbytes && calls.storageType? x == some ty then unanchored x else calls.spelling ty

/-- The arms can supply independent fields just like two inputs
    sharing a parameter. Query the other arm in the same family. -/
private def OperandContext.writtenChoice (a b : Expr)
    (left right : Option String → m OperandType) : m OperandType := do
  let (rows,kind) ← h.writtenTypes [left,right] (fun _ => some "") fun t query => query t
  let [(_,x),(_,y)] := rows | return ⟨rows.head?.map Prod.snd,kind⟩
  let some (x,y) := h.valueArms? x y | return ⟨some x,kind⟩
  return ⟨some (h.scalarChoice a b x y),kind⟩

/-- A selected aggregate loan needs reference storage, even if its
    other alternative supplies a value. Nested choices retain the loan. -/
private def OperandContext.aggregateLoan? (h : OperandContext m) : Expr → Option String
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => h.aggregateLoan? a <|> h.aggregateLoan? b
  | e => (h.declared e).filter fun ty =>
    h.calls.storageType? ty matches some (.ref (.named ..)) | some (.ref (.array ..))

private def OperandContext.declaredStorage? (e : Expr) :=
  (h.declared e).bind h.calls.storageType?

/-- A producer supplies its written arguments and the kind of any
    untyped operands before a receiving slot supplies their defaults. -/
private def OperandContext.inspect (h : OperandContext m) (expected : Option String) (e : Expr)
    (defaults := false) : m OperandType :=
  go defaults expected e
where
  key (defaults : Bool) (ty : Option String) : WrittenQuery := ⟨ty,defaults,h.valueType?.isSome⟩
  go (defaults : Bool) (expected : Option String) : Expr → m OperandType
    | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x => go defaults expected x
    | e@(.call t@{text := "if word", ..} xs@⟨[_,x,y]⟩) =>
      h.writtenCall t xs (key defaults expected) <| do
        if defaults then
          if let some ty := expected.filter (fun t => t != openArgument && openFields t) then
            let some l := (← go defaults expected x).spelling? | return ← go defaults expected y
            let some r := (← go defaults expected y).spelling? | return fixedType l
            return fixedType (h.calls.fillPeer ty l [r])
        let item ← h.writtenChoice x y (fun ctx => go defaults (ctx <|> expected) x)
          (fun ctx => go defaults (ctx <|> expected) y)
        let some first := item.spelling? | return item
        unless (h.calls.storageType? first).any Callables.byteStorage do return item
        let some ty := h.calls.heldDescriptor? (m := Id) h.declaredStorage? e | return item
        return {item with spelling? := some (h.calls.heldSpelling first ty)}
    | .literal .. => pure ⟨none,.digits⟩
    | .boolean .. => pure (fixedType "bool")
    | e@(.name t) => pure ⟨h.declared e,if t.isDecimal then .floating else .typed⟩
    | e@(.window parent ..) | e@(.unary {text := "edit", ..} (.window parent ..)) => do
      if let some ty := h.declared e then return fixedType ty
      let src ← go false (some openArgument) parent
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
      let v ← go false (some openArgument) parent
      let ty := v.spelling?.bind fun t => h.calls.byteFieldType? t field <|> (h.shapes.project t [field.text]).toOption
      return ⟨h.projectedType? expected ty,.typed⟩
    | e@(.unary op x) => do
      if negativeAtom e then return ⟨none,.signed⟩
      if op.text == "!" then return fixedType "bool"
      unless arithmeticInput e do
        let place := if op.text == "&" then .unary op (Expressions.storedReceiver x) else e
        return ⟨h.declared place,.typed⟩
      let item ← go false none x
      let t := item.spelling?.map (h.shapes.numberType h.calls.storageType?)
      return {item with spelling? := if op.text == "-" then t.map arithmeticType else t}
    | e@(.binary op x y) => do
      if predicateSyntax e then return fixedType "bool"
      unless arithmeticOperator op.text do return ⟨none,.typed⟩
      let number := h.shapes.numberType h.calls.storageType?
      Expr.foldInfix arithmeticOperator op x y (fun arg _ => go false none arg) fun op x y left right => do
        let a := left.spelling?.map number
        if (IntegerOp.shift? op.text).isSome then return ⟨a.map arithmeticType,left.kind⟩
        let right ← right
        let b := right.spelling?.map number
        let ty := (a <|> b).map fun t => h.binaryScalar op.text x y (a.getD t) (b.getD t)
        return ⟨ty,left.kind.join right.kind⟩
    | e@(.index parent ..) => do
      if let some ty := h.declared e then return fixedType ty
      let v ← go false (some openArgument) parent
      let ty := v.spelling?.bind fun t => (h.calls.indexedElement? h.shapes t).map Prod.snd
      return ⟨h.projectedType? expected ty,.typed⟩
    | .call t xs@⟨args⟩ =>
      if t.text == "." && expected.isNone then pure ⟨none,.contextual⟩
      else h.writtenCall t xs (key defaults expected) <| h.writtenInput? t args expected defaults fun context x => do
        let v ← go defaults context x.val
        if !defaults || v.spelling?.isSome then return v
        return match v.kind with
          | .signed => fixedType "i64"
          | .digits => fixedType "word"
          | .floating => fixedType "f64"
          | _ => v
    | e@(.awaitTask ..) => h.storedType e ⟨none,.typed⟩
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

@[specialize] private def applicationCount (accept : Token → Bool) : Expr → Nat
  | .call t args => Id.run do
    let mut n := (accept t).toNat
    for x in args do n := n + applicationCount accept x
    return n
  | .unary _ x => applicationCount accept x
  | .binary _ x y => applicationCount accept x + applicationCount accept y
  | _ => 0

private def contextualOperand (e : Expr) := applicationCount (fun t => t.text == ".") e != 0

/-- An application can identify a family missing from one of its peers.
    Collect the typed arguments before consulting any literal defaults. -/
@[specialize] private def OperandContext.completeFields (h : OperandContext m)
    (ty : String) (peers : List β) (term : β → Expr)
    (query : Bool → String → β → m (List String)) (receiver : Option String := none) : m String := do
  unless openFields ty do return ty
  let mut family := ty
  let heads := peers.foldl (fun n peer => n + applicationCount (fun _ => true) (term peer)) 0
  for _ in [:heads] do
    let prior := family
    for peer in peers do
      for ty in ← query false prior peer do
        family := h.matchFields family ty
    if family == prior then break
  if !openFields family then return family
  if let some ty := receiver then
    family := h.calls.fillPeer family ty
    if !openFields family then return family
  let first :: more := (← peers.mapM (query true family)).flatten | return family
  return h.calls.fillPeer family first more

private def OperandContext.defaults (h : OperandContext m) (ty : String) (es : List (Expr × m String)) : m String :=
  h.completeFields ty es Prod.fst fun defaults family (e,actual) => do
    let t := (← h.inspect (some family) e defaults).spelling?
    if defaults && t.isNone && !contextualOperand e then return [← actual]
    return t.toList

/-- A named family supplies context even while its field types are open.
    Integral literals alone cannot supply a missing constructor type. -/
def OperandContext.unresolved? (xs : List Expr) : m (Option Expr) := do
  if xs.any fixedPlace || !xs.any contextualOperand then return none
  let mut first := none
  for e in xs do
    let item ← h.inspect (some openArgument) e
    if item.spelling?.any (· != openArgument) then return none
    match item.kind with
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

private def residentLoan (t : Token) : Bool :=
  t.isIntrinsic && (ResidentRead.ofName? t.text matches some .loan)

def mixedAggregateChoice : String :=
  "A choice cannot mix an aggregate value and a shared loan. Borrow the value with &place, or copy the referent first with dup saved loan if it is copyable."

/-- With places disabled, only a shared reference supplies a loan. -/
def OperandContext.lendsResult (h : OperandContext m) (e : Expr) (places := true) : m Bool :=
  match e with
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => do
    if ← h.lendsResult a places then return ← h.lendsResult b places
    return false
  | .unary {text := "&", ..} _ => pure true
  | e@(.call t ⟨args⟩) => do
    if residentLoan t then return true
    unless resultCall e do return false
    let some (c,_) ← h.lexicalCallee? t args | return false
    let [out] := c.successResults | return false
    return (out.type.bind (h.calls.formalType? c) matches some (.ref _))
  | e => pure ((h.declaredStorage? e).any fun t =>
      (t matches .ref _) || (places && (t matches .named .. | .array ..)))

/-- A value producer constructs its own storage before a shared input borrows it. -/
private def OperandContext.borrowedValue? (formal : Core.Ty) (e : Expr) : m (Option String) := do
  let .ref t := formal | return none
  unless (e matches .call ..) && (t matches .named .. | .array .. | .var _) do return none
  if (h.aggregateLoan? e).isSome then return none
  if ← h.lendsResult e then return none
  return some (h.calls.spelling t)

/-- Select a slot type and an expected result. An open scalar producer
    computes the value before the callee borrows its temporary. -/
@[inline] def OperandContext.inputReceiver (c : Callable) (e : Expr) (f : Source.Formal)
    (hint : Option String) : m (Option String × Option String) := do
  let ty := c.inputType? h.calls h.shapes e f hint
  let choice := e matches .call {text := "if word", ..} _
  if arithmeticInput e || (e matches .call ..) then
    if let some target := ty <|> hint then
      if let some formal := h.calls.storageType? target then
        if let some t ← h.borrowedValue? formal e then return (some t,some t)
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
    if let some ty ← h.integerContext? a b x y then return ty
    if extremum op then return (h.shapes.selectionType? a b x y).getD "word"
  return h.binaryScalar op a b x y mixed

private def OperandContext.scalarValue (e : Expr) (ty : String) :=
  if e matches .unary .. then ty else (h.scalarLoan? ty).getD ty

/-- Explicit loans and choices can require a numeric receiving slot. -/
def needsNumberSlot : Expr → Bool
  | .unary {text := "&", ..} (.name _) => true
  | .call {text := "if word", ..} _ => true
  | _ => false

def OperandContext.choiceType (a b : Expr) (left right : m String) (held : Option Core.Ty) : m String := do
  if let some ty := held then
    if h.calls.aliases.isEmpty then return ty.spelling
    return h.calls.heldSpelling (← left) ty
  if let some ty := h.aggregateLoan? a <|> h.aggregateLoan? b then return ty
  -- An individual arm can need a type argument from its peer.
  -- Match the two before asking either for an ordinary type.
  let candidate := fun (e peer : Expr) =>
    (e matches .call ..) && !(h.declared peer).any h.shapes.isScalar
  if candidate a b || candidate b a then
    let x ← h.inspect (some openArgument) a
    unless x.spelling?.any h.shapes.isScalar do
      let first := fun (ctx : Option String) => if ctx.isNone then pure x else h.inspect ctx a
      let second := fun ctx => h.inspect (ctx <|> some openArgument) b
      if let some ty := (← h.writtenChoice a b first second).spelling? then
        let ty ← if openFields ty then h.defaults ty [(a,left),(b,right)] else pure ty
        -- A scoped record needs the actual lender from an ordinary query.
        if h.aggregate ty &&
            (h.shapes.referent? ty).all (fun r => r.anchor matches .ordinary) then return ty
  let x ← left
  let y ← right
  if x == y then return x
  let some (x,y) := h.valueArms? x y | return x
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
    if f.live then actuals := (f.name,← typeOf x) :: actuals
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

/-- A scalar receiver reads through a place or a loan of a resident. -/
def scalarPlaceRead : Expr → Bool
  | .name .. | .field .. | .index .. | .unary {text := "&", ..} _ => true
  | .call t _ => residentLoan t
  | _ => false

/-- Lend or widen an operand at its declared precision. -/
private def OperandHints.scalarInput? (c : Callable) (f : Source.Formal) (formal : Core.Ty) (x : α) : m (Option String) := do
  let e := h.term x
  if let .unary op _ := e then
    unless arithmeticInput e || (op.text == "&" && formal.isScalar) do return none
  let computed := e matches .call .. | .field .. | .index ..
  if let .ref t := formal then
    unless t.isScalar && c.needsContext f e do return none
    return some (h.calls.spelling (if scalarInputSyntax e then t else formal))
  unless scalarRead formal do return none
  let applied := formal.isScalar && f.type.any (·.back == '>')
  let precision := if applied && c.needsContext f e then some (h.calls.spelling formal) else none
  let declared := h.declared e
  let some ty ← if declared.isSome then pure declared
    else if (computed && applied) || (← h.toOperandContext.lendsResult e) then
      some <$> h.ordinary x
    else pure none | return precision
  let loan := h.toOperandContext.scalarLoan? ty
  if applied then
    if computed && loan.isSome then
      unless (← h.toOperandContext.evidence e) matches .typed do return some (h.calls.spelling formal)
    if let some actual := h.shapes.scalar? (loan.getD ty) then
      if (scalarFit actual formal false).promotion?.isSome then return some (h.calls.spelling formal)
  return loan <|> precision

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
  let mut family := place.filter source.aggregate
  if family.isNone && (destination.isSome || peers matches _ :: _ :: _) then
    let (rows,kind) ← source.writtenTypes peers (fun _ => some "")
      (ordinary := some (h.ordinary ∘ operand)) fun target x => do
        let e := term x
        if computedInput e && !arithmeticInput e then
          return ← source.inspect (target <|> destination <|> some openArgument) e
        return scalar
    if rows.isEmpty then return ⟨destination,kind⟩
    if let some (_,ty) := rows.find? (fun (_,t) => openFields t || source.aggregate t) then
      let ty := destination.elim ty fun t => h.calls.fillPeer ty t
      if !openFields ty then return fixedType ty
      let ty ← source.defaults ty (peers.map fun x => (term x,h.ordinary (operand x)))
      if source.aggregate ty then family := some ty
      else
        let some x ← peers.findM? fun x => do return (← source.aliasInput? (some openArgument) (term x)).isSome
          | return scalar
        family := (some (h.calls.fillPeer ty (← h.ordinary (operand x)))).filter source.aggregate
  let some target := family | return scalar
  return fixedType target

private def OperandHints.scalarInputs (c : Callable) (param : String) (peers : List (Source.Formal × α))
    (hints : Std.HashMap String String := {}) (destination : Option String := none) : m (Option (PeerWidth (Source.Formal × α))) := do
  let peer ← h.aggregatePeer peers Prod.snd destination
  if let some ty := peer.spelling? then
    unless peers.all (fun (f,_) => f.type.bind (h.calls.peerParameter? c) == some param) do return none
    return some ⟨ty,peers⟩
  if hints.isEmpty && !(peer.kind matches .typed) then return none
  h.calls.scalarPeers h.shapes param peers (floating := c.declaredBounds.contains (.floating,param)) fun (f,x) =>
    if let some ty := hints[f.name]? then pure (some ty) else h.typedPeer? x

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
    for next in rest do
      if first == next then continue
      let other ← elementType next
      unless element == other do
        let name := h.calls.nominals.visible
        throw s!"declare an array type for elements of both '{name first}' and '{name next}'"
    if element == .bytes then return "slice<bytes>"
    return h.calls.spelling (.array values.length element)
  liftM resolve

/-- Fixed scalar inputs choose their specialization before destinations.
    Other computed peers supply evidence only for open parameters. -/
def OperandHints.nestedHints
    (c : Callable) (args : List α) (results : List (Option String)) : m (Std.HashMap String String) := do
  let slots := c.inputs
  let mut operands := []
  let mut known := #[]
  let mut hints := {}
  let mut formals : Std.HashMap String Core.Ty := {}
  for f in slots, x in args do
    let formal := h.calls.readType? c f
    if let (some raw, some ty) := (f.type, formal) then
      if !scalarRead ty then formals := formals.insert raw ty
      if let some elem ← h.scalarInput? c f ty x then hints := hints.insert f.name elem
    let shape := formal <|> f.type.bind (h.calls.formalType? c)
    if slots matches [_] then
      if !hints.isEmpty || !c.needsContext f (h.term x) then return hints
      if results.all Option.isNone && !shape.any repeatedInput then return hints
    let value ← shape.elim (pure none) (h.toOperandContext.borrowedValue? · (h.term x))
    operands := (value.elim f (fun t => {f with type := some t}),x) :: operands
  let inputs := operands.reverse
  let outputs := if results.any Option.isSome then c.successResults.zip results else []
  let typed := if hints.isEmpty then h else h.valuePeers
  let resolve := fun raw => formals[raw]? <|> h.calls.formalType? c raw
  let received := outputs.flatMap fun (f,t) =>
    t.elim [] fun ty => h.calls.occurrences c f ty resolve
  for (param,peers) in h.calls.peerGroups c inputs resolve do
    let some (first,_) := peers.head? | continue
    let destination := (received.lookup param).filter h.calls.aggregateInput
    let some width ← typed.scalarInputs c param peers hints destination | continue
    known := known.push (first,width.ty)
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
  let pending := if computed then
    inputs.foldl (fun ps (f,x) =>
      match f.type, (h.declared (h.term x)).bind h.shapes.scalar? with
      | some p, some .word | some p, some (.fp _) => ps.erase p
      | _, _ => ps) c.typeParams
    else c.typeParams
  let openArgs := if structured then c.typeParams.map (·,openArgument) else []
  let mut shapes : Std.HashMap String String := {}
  let mut inspected := #[]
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
      let offered := f.type.map (TypeNames.substitute openArgs)
      if let some ty ← h.toOperandContext.aliasInput? offered (h.term x) then
        shapes := h.toOperandContext.collectShapes c shapes f ty resolve
        -- A whole argument needs all its fields from a complete peer.
        unless openFields ty && (f.type.bind (h.calls.peerParameter? c)).isSome do
          if h.shapes.isScalar ty then known := known.push (f,ty)
          else inspected := inspected.push (f,ty)
  -- Match a shared argument wherever its formal contains it, including
  -- repeated positions in one input. Use its family to read contextual peers.
  if computed then
    let mut positions : Std.HashMap String (List (Source.Formal × α)) := {}
    if pending.any (fun p => openFields (shapes[p]?.getD openArgument)) then
      for pair in inputs.reverse do
        let some t := pair.1.type.bind resolve | continue
        for p in ((Core.TypeGrowth.variables t).map Prod.fst).eraseDups do
          positions := positions.insert p (pair :: positions.getD p [])
    for p in pending do
      let ty := shapes[p]?.getD openArgument
      let receiver := if openFields ty then received.lookup p else none
      if ty == openArgument && receiver.any (!h.calls.aggregateInput ·) then continue
      let peers := positions.getD p []
      let query := fun (defaults : Bool) (target : String) (peer : Source.Formal × α) => do
        let (f,x) := peer
        let target := receiver.elim target fun u => h.calls.fillPeer target u
        let bs := (p,target) :: openArgs
        let slot := f.type.map (TypeNames.substitute bs)
        let some t := (← h.toOperandContext.inspect slot (h.term x) defaults).spelling? | return []
        return (h.calls.occurrences c f t resolve).filterMap fun (q,u) => if p == q then some u else none
      let joint ← h.toOperandContext.completeFields ty peers (h.term ∘ Prod.snd) query receiver
      unless openFields joint do
        known := known.push (parameterEvidence p joint)
  -- Typed places and scalars fix widths before tentative aggregate shapes.
  let (ordered,wider) := if structured then h.toOperandContext.storedPeers c (known ++ inspected) resolve else (known,[])
  known := ordered
  unless contextual || !wider.isEmpty do return hints
  for (f,ty?) in outputs do
    if let some ty := ty? then known := known.push (f,ty)
  -- A lone input without a destination has no peer.
  if known.isEmpty && (inputs matches [_]) then return hints
  let mut selection := (c,[])
  unless known.isEmpty do
    let some instance_ := h.calls.substitution? c known #[] | return hints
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
      let some instance_ := h.calls.substitution? c (known ++ typed) defaults | return hints
      selection := instance_
  let (resolved,bindings) := selection
  for (f,x) in resolved.inputs.zip args do
    let promote := wider.contains f.name
    if promote || (!hints.contains f.name && resolved.needsContext f (h.term x)) then
      let ty := f.type.map (TypeNames.substitute bindings)
      let slot := {f with type := ty}
      let hint := if promote then ty else resolved.inputType? h.calls h.shapes (h.term x) slot (resolved.inputHint slot)
      let some target := hint | continue
      hints := hints.insert f.name target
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
  let bindings ← liftM <| proc.inputBindings selected defaults h.calls.parameters h.calls.aliasScope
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
