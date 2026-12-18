-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Children
import Vive.Core.TypeGrowth.Variables
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.CodeNames.Mask
import Vive.Surface.Frame.ConstructorShape
import Vive.Surface.Frame.TypeNet

/-! Operand types before evaluation, shared by calls and constructors. -/
namespace Vive.Surface.Frame

/-- Lexical evidence available before evaluating an operand. -/
structure OperandContext (m : Type → Type) where
  calls : Callables
  shapes : RecordShapes
  groups : Source.InputGroups
  declared : Expr → Option String
  target : Token → m String
  reuse : (q : ProducerQuery) → Expr → m q.Answer → m q.Answer
  valueType? : Option (Expr → m String) := none

/-- An operand can supply its ordinary type when no place fixes the context. -/
structure OperandHints (m : Type → Type) (α : Type) extends OperandContext m where
  term : α → Expr
  ordinary : α → m String

/-- A forwarded place can supply a type. Only a written expression
    needs the recursive query on the original syntax. -/
private def operandRows? (groups : Source.InputGroups) (roles : Option Source.LogicalCall)
    (slots : List α) (name : α → String) (operands : List (Expr × Option β)) :
    Option (List (α × Expr × Option β)) := do
  unless operands.any (rangeArgument ·.1) do return slots.zip operands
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

private def writtenOperands? (groups : Source.InputGroups) (roles : Option Source.LogicalCall)
    (slots : List α) (name : α → String) (args : List Expr) (receiver : Option Expr := none) :
    Option (List (α × Expr × Option {x // x ∈ args})) := do
  let operands := args.attach.map fun x => (x.val,some x)
  let operands := receiver.elim operands fun e => (e,none) :: operands
  operandRows? groups roles slots name operands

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

def Callables.readsScalar (s : Callables) (c : Callable) (f : Source.Formal) (complete : Bool) :=
  (!complete || c.logical) && (s.readType? c f).any scalarRead

private def OperandContext.readInputType (c : Callable) (f : Source.Formal) (ty : String) : String :=
  match h.scalarLoan? ty with
  | some t => if (h.calls.readType? c f).any scalarRead then t else ty
  | none => ty

/-- Read a scalar place at a detached operand. An address in a complete
    physical frame or at a reference input still supplies the loan. -/
def Callables.InputViews.valuePlace? (v : Callables.InputViews) (c : Callable) (complete : Bool)
    (f : Source.Formal) (e : Expr) : Option Expr := do
  let .unary {text := "&", ..} place := e | none
  guard (v.calls.readsScalar c f complete)
  let ty ← v.shapes.placeEvidence v.lookup place
  guard (v.shapes.isScalar ty || (v.shapes.scalarLoan? ty).isSome)
  return place

private def NamedConstructor.spelling (c : NamedConstructor) :=
  (c.written? <|> c.tag).getD ".(...)"

/-- Keep the loan role for two loan arms. Their common integer width
    can still serve a receiver that asks to read the values. -/
private def OperandContext.choiceArms? (x y : String) (written := false) : Option (String × String) := do
  if x == y then return (x,y)
  let l := h.scalarLoan? x
  let r := h.scalarLoan? y
  let shared := l.isSome && r.isSome
  let a := l.getD x
  let b := r.getD y
  if shared || written then
    if let (some u,some v) := (h.shapes.scalar? a,h.shapes.scalar? b) then
      let fit := scalarFit u v false
      if !(u matches .fp _) && !(v matches .fp _) &&
          (fit matches .checked) && (scalarFit v u false matches .checked) then none
      if shared then
        let t := if fit.promotion?.isSome then y else x
        return (t,t)
  return (a,b)

/-- Choose the common scalar storage. A pair of loans may need a fresh descriptor. -/
private def OperandContext.scalarChoice (a b : Expr) (x y : String) : String := Id.run do
  if x == y then return x
  let sx := h.shapes.scalar? x
  let sy := h.shapes.scalar? y
  if sx.isNone && sy.isNone then
    if h.calls.parameters.contains x && h.calls.storageType? y == some (.var x) then return y
    return x
  let left := h.shapes.resolvedNumberType h.calls.storageType? x sx
  let right := h.shapes.resolvedNumberType h.calls.storageType? y sy
  if left == "bool" && right == "bool" then return "bool"
  return (h.shapes.selectionType? a b left right).getD "word"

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

/-- A computed argument can owe its width to a field or a loan of
    another argument. Gather all scalar occurrences before matching it. -/
private def OperandContext.writtenPeers (c : Callable) (inputs : TypeEvidence) :
    TypeEvidence := Id.run do
  let some (_,first) := inputs[0]? | return inputs
  if inputs.all (fun (f,t) => t == first && !f.type.any (appliedParameter c.typeParams)) then return inputs
  let source := {h.calls with parameters := openArgument :: h.calls.parameters}
  let mut widths : Core.TypeBindings.Env := []
  let widen := fun (bs : Core.TypeBindings.Env) p (t : Core.Ty) =>
    if t.isScalar && (bs.lookup p).all (fun old => (scalarFit old t false).promotion?.isSome)
    then (p,t) :: bs else bs
  for (f,ty) in inputs do
    let some formal := f.type.bind (h.calls.formalType? c) | continue
    let some actual := source.storageType? ty | continue
    let item := if formal matches .ref _ then actual.referent else actual
    widths := Core.TypeBindings.gather (m := Id) widen widths formal.referent item
  let selected : TypeEvidence := widths.toArray.map fun (p,t) =>
    ({name := "", type := some p, live := false},h.calls.spelling t)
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
    (expected : Option String) (defaults : Bool) : m (Option (OperandType ⊕ (Callable × Option Expr × Bool))) := do
  if let .fromBits ty := t.role then return some (.inl (fixedType ty))
  if t.isIntrinsic then
    if let some kind := ResidentRead.ofName? t.text then
      return (h.calls.itemType? kind (args.head?.bind h.declared)).map fun ty => .inl (fixedType ty)
  let received := if t.text == "." then do
    let (ty,.named ctor) ← constructorType? h.shapes h.calls t expected | none
    some (ty,ctor)
    else contextualCase? h.shapes t expected
  let construct : String → NamedConstructor → Option (OperandType ⊕ (Callable × Option Expr × Bool)) := fun name ctor => do
    unless ctor.needsInference do return .inl (fixedType name)
    if !defaults && args.all (· matches .literal ..) then
      let family := if expected == some openArgument then
        some (h.calls.spelling (.named ctor.family (ctor.shape.parameters.map fun _ => .var openArgument)))
        else none
      return .inl ⟨family,.digits⟩
    let fields ← (ctor.shape.fields ctor.spelling ctor.tag).toOption
    return .inr (ctor.signature h.calls fields,none,false)
  if let some (_,c) := received then
    -- The destination supplies the family. Match its arguments from the fields.
    return construct c.family {c with args := []}
  if let some worker ← h.lexicalCallee? t args then return some (.inr (worker.1,worker.2,true))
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
  let formal ← f.type
  let decl := if let some (.ref t) := s.formalType? c formal then s.spelling t else formal
  let some target := expected | return decl
  if f.type == out.type || (target == openArgument && c.typeParams.contains decl) then return target
  if expected == out.type then return decl
  let args := if target == openArgument then [] else
    ((s.substitution? c #[(out,target)] #[] (lexical := true)).map (·.2)).getD []
  let missing := if openFields target then c.typeParams.map (·,openArgument) else []
  return TypeNames.substitute (args ++ missing) decl

/-- Without an enclosing result, a singleton input needs no joint match
    if its own producer already declares the required shape. A case name
    still depends on the receiving variant, even beside a lexical worker. -/
private def OperandContext.suppliesShape (e : Expr) (formal : Core.Ty) : m Bool := do
  let ty := formal.referent
  if ty matches .var _ then
    return !((formal matches .ref _) && (e matches .call {text := "if word", ..} _))
  let .call t xs := e | return false
  if let .named n _ := ty then
    if ((h.shapes.lookup? n).bind (·.case? t.operandName.text)).isSome then return false
  let some (.inr (p,_)) ← h.writtenSource? t xs.toList none false | return false
  let some result := p.onlyResult?.bind (h.calls.formalType? p) | return false
  return (ty.receiverBindings? result.referent).isSome

private def OperandContext.aggregate (ty : String) :=
  !openFields ty && !h.shapes.isScalar ty && h.calls.aggregateInput ty

private def writtenTypes (peers : List β) (query : β → m OperandType) :
    m (List (β × String) × Evidence) := do
  let mut rows := []
  let mut kind := Evidence.digits
  for x in peers do
    let item ← query x
    kind := kind.join item.kind
    if let some t := item.spelling? then rows := (x,t) :: rows
  return (rows.reverse,kind)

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

private def OperandContext.writtenInput? (t : Token) (args : List Expr) (expected : Option String)
    (input : Option String → {x // x ∈ args} → m OperandType) : m OperandType := do
  let input := if expected.any openFields then fun ctx x => do
      let v ← input ctx x
      if ctx == some openArgument && arithmeticInput x.val then return v
      h.storedType x.val v
    else input
  let unknown := fun (k : Evidence) => (⟨none,k⟩ : OperandType)
  if membership t.text then return fixedType "bool"
  if CodeMask.conditional t args then return fixedType "word"
  if t.intrinsic "static" then return unknown .floating
  if t.floatIntrinsic?.isSome then return ← h.floatOperands args.attach (input none)
  if contextualConstructor t.text then
    let elem := expected.bind fun ty => (h.calls.indexedElement? h.shapes ty).map Prod.snd
    if t.text == "[]" || elem.isSome then
      let openElem := expected.filter (· == openArgument)
      let (rows,k) ← writtenTypes args.attach (input (elem <|> openElem))
      let mut selected := none
      for (_,raw) in rows do
        let ty := (h.scalarLoan? raw).getD raw
        if let some u := selected then
          unless h.shapes.integerFit (some u) (some ty) matches .wider _ do continue
        selected := some ty
      let some ty := selected <|> openElem | return unknown k
      let some item := h.calls.writtenType? ty | return unknown k
      return ⟨some (h.calls.spelling (.array args.length item)),k⟩
  let some source ← h.writtenSource? t args expected false | return unknown (if t.isIntrinsic then .typed else .contextual)
  if let .inl item := source then return item
  let .inr (c,receiver,_) := source | return unknown .typed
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
  let (rows,kind) ← writtenTypes relevant
    fun (f,e,source) => do
      let context := h.calls.receiving? c f out e expected
      let item ← if let some x := source then input context x
        else pure ⟨h.declared e,(literalSign? e).elim .typed (fun b => if b then .signed else .digits)⟩
      let decl := f.type.getD ""
      if f.type == out.type || params.contains decl || (h.calls.formalType? c decl).any
          (fun u => u.anyTerm fun | .var p => params.contains p | _ => false) then return item
      return {item with kind := .digits}
  let kind := if params.isEmpty then .typed else kind.join bound
  if rows.isEmpty then
    unless ty.back == '>' && (result matches some (.array ..) | some (.named ..)) do return unknown kind
    return ⟨some (TypeNames.substitute (c.typeParams.map (·,openArgument)) ty),kind⟩
  let mut provided := #[]
  for ((f,_,_),actual) in rows do
    provided := provided.push (f,h.readInputType c f actual)
  let some (_,first) := provided[0]? | return unknown kind
  let ty := if c.frame.member.isNone && c.typeParams.contains ty && provided.all
      (fun (f,t) => f.type == out.type && t == first) then some first
    else h.calls.inferredResult? c (h.writtenPeers c provided) #[] true
  let some t := ty | return unknown kind
  unless openFields t do return fixedType t
  let scope := {h.calls with parameters := openArgument :: h.calls.parameters}
  if (scope.storageType? t).map Core.Ty.referent == some (.var openArgument) then
    return ⟨expected.filter (· == openArgument),kind⟩
  return ⟨ty,kind⟩

private def OperandContext.readsBoolean (ty : String) :=
  h.shapes.boolean ((h.scalarLoan? ty).getD ty)

/-- The arms can supply independent fields just like two inputs
    sharing a parameter. Query the other arm in the same family. -/
private def OperandContext.writtenChoice (a b : Expr)
    (l r : OperandType) : OperandType := Id.run do
  let kind := l.kind.join r.kind
  let (some x,some y) := (l.spelling?,r.spelling?) | do
    let ty := l.spelling? <|> r.spelling?
    let missing := if l.spelling?.isNone then l.kind else r.kind
    if ty.any h.readsBoolean then return ⟨none,missing⟩
    return ⟨ty,kind⟩
  let some (x,y) := h.choiceArms? x y true | return ⟨none,kind⟩
  return ⟨some (h.scalarChoice a b x y),kind⟩

private def OperandContext.declaredStorage? (e : Expr) :=
  (h.declared e).bind h.calls.storageType?

/-- A producer supplies its written arguments and the kind of any
    untyped operands before a receiving slot supplies their defaults. -/
private def OperandContext.inspect (h : OperandContext m) (expected : Option String) : Expr → m OperandType
  | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x => h.inspect expected x
  | e@(.call {text := "if word", ..} ⟨[_,x,y]⟩) =>
    h.reuse (.written expected h.valueType?.isSome) e <| do
      let item := h.writtenChoice x y (← h.inspect expected x) (← h.inspect expected y)
      let some first := item.spelling? | return item
      unless (h.calls.storageType? first).any Callables.byteStorage do return item
      let some ty := h.calls.heldDescriptor? (m := Id) h.declaredStorage? e | return item
      return {item with spelling? := some (h.calls.spelling ty)}
  | .literal .. => pure ⟨none,.digits⟩
  | .boolean .. => pure (fixedType "bool")
  | e@(.name t) => pure ⟨h.declared e,if t.isDecimal then .floating else .typed⟩
  | e@(.window parent ..) | e@(.unary {text := "edit", ..} (.window parent ..)) => do
    if let some ty := h.declared e then return fixedType ty
    if (parent.members id).1 matches .index .. then
      if let some query := h.valueType? then return fixedType (← query e)
    let src ← h.inspect (some openArgument) parent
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
    if let some query := h.valueType? then return fixedType (← query e)
    let v ← h.inspect (some openArgument) parent
    let owner := v.spelling? <|> do
      guard (Core.ByteLiterals.quoted (← parent.bareName?).text)
      return "bytes"
    let ty := owner.bind fun t =>
      h.calls.byteFieldType? t field <|> (h.shapes.project t [field.text]).toOption <|> do
        guard (Callables.byteMeasure (← h.calls.storageType? t) field.text)
        return "word"
    return ⟨ty.filter (!openFields ·),.typed⟩
  | e@(.unary op x) => do
    if negativeAtom e then return ⟨none,.signed⟩
    if op.text == "!" then return fixedType "bool"
    unless arithmeticInput e do
      let place := if op.text == "&" then .unary op (Expressions.storedReceiver x) else e
      let declared := h.declared place
      if declared.isNone && op.text == "&" then
        let field ← h.inspect none x
        if field.kind matches .typed then
          if let some ty := field.spelling?.filter h.shapes.isScalar then return fixedType ("ref<" ++ ty ++ ">")
      return ⟨declared,.typed⟩
    let item ← h.inspect none x
    let t := item.spelling?.map (h.shapes.numberType h.calls.storageType?)
    return {item with spelling? := if op.text == "-" then t.map arithmeticType else t}
  | e@(.binary op x y) => do
    if predicateSyntax e then return fixedType "bool"
    unless arithmeticOperator op.text do return ⟨none,.typed⟩
    let number := h.shapes.numberType h.calls.storageType?
    Expr.foldInfix arithmeticOperator op x y (fun arg _ => h.inspect none arg) fun op x y left right => do
      let a := left.spelling?.map number
      if (IntegerOp.shift? op.text).isSome then
        if a == some "bool" then return ⟨none,.digits⟩
        return ⟨a.map arithmeticType,left.kind⟩
      let right ← right
      let b := right.spelling?.map number
      if a == some "bool" && b == some "bool" then return ⟨none,.digits⟩
      if b.isNone && a == some "bool" then return right
      if a.isNone && b == some "bool" then return left
      let ty := (a <|> b).map fun t => h.shapes.operandType x y (a.getD t) (b.getD t) (commonArithmetic op.text)
      return ⟨ty,left.kind.join right.kind⟩
  | e@(.index parent ..) => do
    if let some ty := h.declared e then return fixedType ty
    if let some query := h.valueType? then return fixedType (← query e)
    let v ← h.inspect (some openArgument) parent
    let ty := v.spelling?.bind fun t => (h.calls.indexedElement? h.shapes t).map Prod.snd
    return ⟨ty.filter (!openFields ·),.typed⟩
  | e@(.call t ⟨args⟩) =>
    if t.text == "." && expected.isNone then pure ⟨none,.contextual⟩
    else h.reuse (.written expected h.valueType?.isSome) e <| h.writtenInput? t args expected fun context x => h.inspect context x.val
  | e@(.awaitTask ..) => h.storedType e ⟨none,.typed⟩
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

def OperandContext.yieldType? (h : OperandContext m) (e : Expr) : m (Option String) := do
  if let .name t := e then return if t.isDecimal then none else h.declared e
  if e matches .literal .. then return none
  if e matches .boolean .. then return some "bool"
  let item ← h.inspect none e
  return if item.kind matches .typed then item.spelling?.filter (!openFields ·) else none

/-- A forwarded row may have independently determined generic widths.
    Otherwise let the receiving slots supply the missing context. -/
def OperandContext.yieldCall (h : OperandContext m) (c : Callable) (args : List Expr) : m Callable := do
  if c.typeParams.isEmpty then return c
  let some row := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args | return c
  let mut known := #[]
  for (f,e,_) in row do
    if let some ty ← h.yieldType? e then known := known.push (f,h.readInputType c f ty)
  return (h.calls.inferStorage c (h.writtenPeers c known)).toOption.getD c

private abbrev Producer := TypeNet.Build TypeNet.Key

private def OperandContext.valueRead? (c : Callable) (f : Source.Formal) (item : Expr) : Option Core.Ty := do
  guard (item matches .name ..)
  let .ref ty ← h.declaredStorage? item | none
  guard (ty.isScalar && (h.calls.readType? c f).any scalarRead)
  return ty

private def OperandContext.netFields (arm : String) (args : List (Expr × Option TypeNet.Key)) :
    TypeNet.FieldMap := fun name => do
  let shape ← h.shapes.lookup? name
  let tag := if arm.isEmpty then none else some arm
  let fields ← (shape.fields name tag).toOption
  let proc := NamedConstructor.signature ⟨name,none,shape,[],tag⟩ h.calls fields
  let slots ← operandRows? h.groups proc.frame.logical proc.inputs (·.name) args
  let relevant := slots.filter fun (f,_,_) => f.type.any (needsTypeArgument proc.typeParams)
  let row : List (Core.Ty × TypeNet.FieldValue) ← relevant.mapM fun (f,value,src) => do
    let formal ← f.type.bind (h.calls.formalType? proc)
    if let .unary {text := "..", ..} arg := value then
      if (literalSign? arg).isSome || (arg matches .boolean .. | .name ..) then
        return (formal,.again (← src))
      if let some ty := h.declaredStorage? arg then return (formal,.value ty)
    if let some ty := h.valueRead? proc f value then return (formal,.value ty)
    if let some key := src then return (formal,.input key)
    let ty ← h.declared value <|> (do
      let .field p fld := value | none
      (h.shapes.project (← h.declared p) [fld.text]).toOption)
    return (formal,.value (← h.calls.storageType? ty))
  return (shape.parameters,row)

private def bindInputs (c : Callable) (row : List (Core.Ty × Producer)) :
    TypeNet.Build TypeNet.Bindings := do
  let bounds := c.declaredBounds
  let keys ← c.typeParams.mapM fun p =>
    TypeNet.parameter (bounds.contains (.floating,p)) (bounds.contains (.integer,p))
  let bindings := Std.HashMap.ofList (c.typeParams.zip keys)
  for (formal,value) in row do
    TypeNet.argument bindings formal (← value)
  return bindings

private inductive Access where
  | hold | value | borrow | window | selected

private def Access.peels (mode : Access) (elem : Core.Ty) :=
  (mode matches .borrow | .window) || ((mode matches .value | .selected) && (elem.isScalar || (elem matches .var _)))

private def suppliedType (read : Access) (ty : Core.Ty) : Producer :=
  let t := match ty with
    | .ref elem => if read.peels elem then elem else ty
    | _ => ty
  TypeNet.scalar t

private def OperandContext.netFixed (read : Access) (t : OperandType) : Option Producer := do
  if let some raw := t.spelling? then
    let ty ← h.calls.storageType? raw
    return suppliedType read ty
  match t.kind with
  | .floating => return TypeNet.floating
  | .digits => return TypeNet.number false
  | .signed => return TypeNet.number true
  | _ => none

/-- An ordinary call accepts an expected result type directly. A
    compound expression needs a receiving place to carry that width. -/
def resultCall : Expr → Bool
  | .call t _ =>
    t.text != "if word" && !t.isIntrinsic && !t.isConstructor
  | _ => false

def lendingArms : Expr → List Expr → List Expr
  | .call {text := "if word", ..} ⟨[_,a,b]⟩, rest => lendingArms a (lendingArms b rest)
  | e, rest => e :: rest

private def residentLoan (t : Token) : Bool :=
  t.isIntrinsic && (ResidentRead.ofName? t.text matches some .loan)

/-- A scalar receiver reads through a place or a loan of a resident. -/
def scalarPlaceRead : Expr → Bool
  | .name .. | .field .. | .index .. | .unary {text := "&", ..} _ => true
  | .call t _ => residentLoan t
  | _ => false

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

private def OperandContext.netFormal? (c : Callable) (f : Source.Formal) (_e : Expr) : m (Option (Core.Ty × Access)) := do
  let some t := f.type.bind (h.calls.formalType? c) | return none
  if (TypeNet.windowElement? t).isSome then return some (t,.window)
  return some (match t with | .ref v => (v,.borrow) | _ => (t,.value))

/-- Whole loans and windows share the element of the lending storage. -/
private def OperandContext.inputValue? (c : Callable) (f : Source.Formal)
    (formal : Core.Ty) (item : Expr) : m (Option Core.Ty) := do
  if (TypeNet.windowElement? formal).isSome && (item matches .call ..) then return none
  unless formal matches .view .. | .slice _ | .named "mutslice" [_] do
    return h.valueRead? c f item
  let parent := match item with
    | .window src .. | .unary {text := "edit", ..} (.window src ..) => src
    | .unary {text := "edit", ..} src => src
    | src => src
  let src ← if let some t := h.declaredStorage? parent then pure (some t)
    else do pure ((← h.inspect none parent).spelling?.bind h.calls.storageType?)
  let some ty := src | return none
  if formal.isTypedView && ty.isOctetView then return some (.view formal.isExclusiveView .octet)
  if (Core.ExclusiveSlices.element? formal).isSome then
    if let .buf elem := ty then return some (.named "mutslice" [elem])
    return some ty
  return (Callables.typedWindow? ty false (some formal)).map Prod.snd

private def OperandContext.networkCall (read : Access) (e : Expr) (t : Token) (args : List Expr)
    (child : {x // x ∈ args} → Access → m (Option Producer)) : m (Option Producer) := do
  if membership t.text then return some (TypeNet.scalar .boolean)
  let array := t.text == "[]"
  let fp := t.floatIntrinsic?.isSome
  let source ← if fp || array || t.text == "." then pure none else h.writtenSource? t args none true
  if let some (.inl ty) := source then return h.netFixed read ty
  if let some (.inr (c,receiver,worker)) := source then
    let some raw := c.onlyResult? | return none
    let some result := h.calls.formalType? c raw | return none
    unless needsTypeArgument c.typeParams (unanchored raw) do return some (suppliedType read result)
    let elem := match result with | .ref t => t | _ => result
    let body : m (Option Producer) := do
      let some slots := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args receiver | return none
      let mut row := []
      for (f,item,value) in slots do
        unless f.type.any (needsTypeArgument c.typeParams) do continue
        let some (formal,mode) ← h.netFormal? c f item | return none
        let input ← if let some ty := (← h.inputValue? c f formal item) then pure (some (TypeNet.scalar ty)) else if let some x := value then child x mode
          else pure ((h.declared item).bind (h.netFixed .value ∘ fixedType))
        let some build := input | return none
        row := (formal,build) :: row
      return some <| do TypeNet.term (← bindInputs c row) elem
    unless worker do return ← body
    let output ← h.reuse (.worker h.valueType?.isSome) e <| do
      let some value ← body | return none
      return TypeNet.summarize value
    if !read.peels elem && (result matches .ref _) then
      let some build := output | return none
      return some <| do
        let held ← TypeNet.held (← build)
        TypeNet.term (Std.HashMap.ofList [("",held)]) (.ref (.var ""))
    return output
  if !fp && !array && t.text != "." && t.isIntrinsic then
    return h.netFixed read (← h.storedType e (← h.inspect none e))
  let mut fields : List (Option Producer) := []
  for x in args.attach do
    if operandRange? x.val matches some .scope | some (.fields _) then
      fields := none :: fields
    else
      let some build ← child x .value | return none
      fields := some build :: fields
  return some <| do
    let ids ← fields.reverse.mapM fun f => f.mapM id
    let keys := ids.filterMap id
    if array || fp then
      let item ← if fp then TypeNet.floating else TypeNet.fresh
      for key in keys do TypeNet.link item key
      if fp then return item
      return ← TypeNet.term (Std.HashMap.ofList [("",item)]) (.array args.length (.var ""))
    let arm := if t.text.front == '.' then t.text.drop 1 else t.operandName.text
    TypeNet.construct arm ids (fun inputs => h.netFields arm (args.zip inputs))

private def OperandContext.contextualOperand (h : OperandContext m) : Expr → m Bool
  | e@(.call t args) => h.reuse .contextual e <| do
    if t.text == "." then return true
    for x in args do
      if ← h.contextualOperand x then
        let some (c,_) ← h.lexicalCallee? t args.toList | return true
        return c.onlyResult?.all (needsTypeArgument c.typeParams ∘ unanchored)
    return false
  | .unary _ x => h.contextualOperand x
  | .binary _ x y => do
    if ← h.contextualOperand y then return true
    h.contextualOperand x
  | _ => pure false

private def OperandContext.peerCandidate (e : Expr) : m Bool := do
  if e matches .call .. then return true
  if arithmeticInput e then return ← h.contextualOperand e
  return false

private def OperandContext.netOrdinary (read : Access) (e : Expr) : m (Option Producer) := do
  return h.netFixed read (← h.storedType e (← h.inspect none e))

private abbrev Child (bound : Expr) := {arg : Expr // sizeOf arg < sizeOf bound}
private abbrev ArithmeticParts (bound : Expr) := Child bound × List (Option (Child bound))

/-- The last non-shift prefix without an anonymous conversion can
    resolve its width on its own. Keep that lookup, then add the remaining
    operands in source order. A shift needs only its left operand here. -/
private def arithmeticSpine (bound : Expr) (op : Token) (x y : Expr) (hx : sizeOf x < sizeOf bound) (hy : sizeOf y < sizeOf bound)
    (spine : Array (Child bound × Child bound × Bool) := #[]) : Array (Child bound × Child bound × Bool) :=
  let spine := spine.push (⟨x,hx⟩,⟨y,hy⟩,(IntegerOp.shift? op.text).isSome)
  match x,hx with
  | .binary t a b,h =>
    if arithmeticOperator t.text then
      arithmeticSpine bound t a b (Nat.lt_trans (by simp_wf; omega) h)
        (Nat.lt_trans (by simp_wf; omega) h) spine
    else spine
  | _,_ => spine
termination_by sizeOf x

private def OperandContext.arithmeticParts (bound : Expr) (op : Token) (x y : Expr)
    (hx : sizeOf x < sizeOf bound) (hy : sizeOf y < sizeOf bound) : m (Bool × ArithmeticParts bound) := do
  let mut all : ArithmeticParts bound := (⟨x,hx⟩,[])
  let mut start := none
  let mut keep := true
  for (a,b,shift) in arithmeticSpine bound op x y hx hy do
    all := (a,(if shift then none else some b) :: all.2)
    keep ← if keep && shift then pure true else h.contextualOperand b.val
    if keep then start := some all
  if ← h.contextualOperand all.1.val then return (false,all)
  return (start.isNone,start.getD all)

private def OperandContext.network (h : OperandContext m) (read : Access) : Expr → m (Option Producer)
  | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x => h.network read x
  | .call {text := "if word", ..} ⟨[_,x,y]⟩ => do
    let some a ← h.network read x | return none
    let some b ← h.network read y | return none
    return some <| do
      let i ← a
      let j ← b
      if read matches .window then return ← TypeNet.joinWindows i j
      TypeNet.alternative (read matches .selected) i j
  | e@(.call t ⟨args⟩) => h.networkCall read e t args fun x mode => h.network mode x.val
  | e@(.binary op x y) => do
    unless arithmeticOperator op.text do return ← h.netOrdinary read e
    let (inspect,first,rest) ← h.arithmeticParts (.binary op x y) op x y (by simp_wf; omega) (by simp_wf; omega)
    if inspect then
      let t ← h.inspect none e
      if t.spelling?.isSome then return h.netFixed read t
      if let some neg := literalSign? e then return some (TypeNet.calculation neg)
    let some a ← h.network .value first.val | return none
    let mut bs := #[]
    for item in rest do
      if let some q := item then
        let some b ← h.network .value q.val | return none
        bs := bs.push (some b)
      else bs := bs.push none
    return some <| do
      let mut i ← a
      for b in bs do
        if let some p := b then i ← TypeNet.arithmetic i (← p)
        else i ← TypeNet.numericOperand i
      return i
  | e@(.unary _ x) => do
    unless arithmeticInput e do return ← h.netOrdinary read e
    unless ← h.contextualOperand e do
      let t ← h.inspect none e
      if t.spelling?.isSome || integerAtom e then return h.netFixed read t
      if let some neg := literalSign? e then return some (TypeNet.calculation neg)
    return (← h.network .value x).map (· >>= TypeNet.numericOperand)
  | e => h.netOrdinary read e
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | exact first.property | exact q.property | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

def OperandContext.yieldNetwork? (h : OperandContext m) (e : Expr) (scalar := false) :=
  h.network (if scalar then .selected else .hold) e

/-- Partially determined constructors can supply different type
    arguments even when no single arm supplies an entire type. -/
def Callables.yieldType? (calls : Callables) (arms : List (Option TypeNet.Producer)) (shared := false) (defaults := true) :
    Except String (Option String) := do
  let a :: rest := arms.filterMap id | return none
  let group : TypeNet.Build (List TypeNet.Key) := do
    let read := if shared then id else TypeNet.scalarValue
    let mut i ← read a
    for b in rest do i ← TypeNet.alternative false i (← read b)
    return [i]
  let name := fun t => calls.nominals.visible (calls.spelling t)
  let some [ty] ← TypeNet.infer group (some name) defaults | return none
  return some (calls.spelling ty)

private def OperandContext.solvePeers [MonadLiftT (Except String) m] (peers : List Expr) (numeric := false) (target : Option String := none)
    (read := Access.hold) (choice := false) : m (Option String) := do
  let shared := choice && (read matches .hold)
  let valueChoice := read matches .value
  let mut builds := []
  for peer in peers do
    let some b ← h.network (if choice && valueChoice && target.isSome then .selected else read) peer | return none
    builds := b :: builds
  let group : TypeNet.Build (List TypeNet.Key) := do
    let i ← match valueChoice, builds with
      | true, [a] => if target.isSome then a else a >>= TypeNet.numericResult
      | true, [a,b] => do (if choice then TypeNet.alternative target.isSome else TypeNet.arithmetic) (← a) (← b)
      | _, _ => do
        let i ← TypeNet.fresh
        for b in builds do TypeNet.link i (← b)
        pure i
    if let some actual := target.bind h.calls.storageType? then
      if valueChoice then TypeNet.numericDestination i actual choice
      else TypeNet.destination i actual
    return [i]
  let some [t] ← liftM (TypeNet.infer group) | return none
  let ty := h.calls.spelling t
  let scalar := scalarRead (if shared then t.referent else t)
  if (h.aggregate ty || (numeric && scalar)) && (h.shapes.referent? ty).all (fun r => r.anchor matches .ordinary) then return some ty
  return none

/-- The alternatives of an inferred aggregate choice must agree on
    whether they supply a shared reference, including nested choices. -/
def OperandContext.sharedChoice? (h : OperandContext m) : Expr → m (Option Bool)
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => do
    let some role ← h.sharedChoice? a | return none
    return (← h.sharedChoice? b).filter (· == role)
  | e => do return some (← h.lendsResult e false)

/-- A value producer constructs its own storage before a shared input borrows it. -/
private def OperandContext.borrowedValue? (formal : Core.Ty) (e : Expr) : m (Option String) := do
  if let some elem := TypeNet.windowElement? formal then
    if elem == .bytes || !(e matches .call ..) then return none
    let some producer ← h.network .hold e | return none
    return (TypeNet.windowParent? producer elem).map h.calls.spelling
  let .ref t := formal | return none
  unless (e matches .call ..) && (t matches .named .. | .array .. | .buf _ | .var _) do return none
  if ← h.lendsResult e then return none
  if e matches .call {text := "if word", ..} _ then
    if (← h.sharedChoice? e).isNone then return none
  return some (h.calls.spelling t)

/-- A comparison can determine an open result from the opposite operand.
    Inputs that determine the worker or require a numeric width take priority. -/
private def OperandContext.comparisonType? (value peer : Expr) : m (Option String) := do
  unless resultCall value || (value matches .call {text := "if word", ..} _) do return none
  if (← h.inspect none value).spelling?.isSome then return none
  let some output ← h.network .value value | return none
  unless TypeNet.infer (do return [← output]) matches .ok none do return none
  let some other ← h.network .value peer | return none
  let .ok (some [ty]) := TypeNet.infer (do return [← other]) | return none
  return (some (h.calls.spelling ty)).filter h.shapes.isScalar

private def OperandContext.openScalar (h : OperandContext m) : Expr → m Bool
  | .binary op x y => do
    unless arithmeticOperator op.text do return false
    Expr.foldInfix arithmeticOperator op x y (fun a _ => h.openScalar a) fun t _ _ left right =>
      if left || (IntegerOp.shift? t.text).isSome then pure left else right
  | .unary _ x => h.openScalar x
  | e@(.call t _) => do
    if t.text == "." then return true
    unless resultCall e || t.text == "if word" do return false
    if (← h.inspect none e).spelling?.all openFields then return true
    unless ← h.contextualOperand e do return false
    let some value ← h.network .value e | return true
    return !(TypeNet.infer (do return [← value]) matches .ok (some _))
  | _ => pure false
termination_by e => sizeOf e

/-- Resolve a numeric width before defaulting any operand. Predicates
    take their peer's width. A shift count has its own width. -/
def OperandContext.contextualScalar? [MonadLiftT (Except String) m]
    (e : Expr) (other : Option Expr := none) (target : m (Option String) := pure none)
    (compared := false) : m (Option String) := do
  if compared then
    if let some b := other then
      if let some ty ← h.comparisonType? e b then return some ty
      if let some ty ← h.comparisonType? b e then return some ty
  unless ← h.openScalar e do
    let some peer := other | return none
    unless ← h.openScalar peer do return none
  return (← h.solvePeers (e :: other.toList) true (← target) .value compared).filter fun ty =>
    (h.shapes.scalar? ty).any (· != .boolean)

private def OperandContext.inputProducers (c : Callable) (inputs : List (Source.Formal × Expr)) (selected := false) :
    m (Option (List (Core.Ty × TypeNet.Producer))) := do
  let mut row := []
  for (f,e) in inputs do
    unless f.type.any (needsTypeArgument c.typeParams) do continue
    let some (formal,mode) ← h.netFormal? c f e | return none
    let build ← if let some ty := (← h.inputValue? c f formal e) then pure (some (TypeNet.scalar ty))
      else h.network (if selected && (mode matches .value) then .selected else mode) e
    let some build := build | return none
    row := (formal,build) :: row
  return some row

/-- Project individual results from one input graph. An unresolved
    conversion in one parameter cannot take a default from another. -/
def OperandContext.yieldGraph? (h : OperandContext m) (c : Callable) (args : Array Expr) :
    m (Option (Array (Option TypeNet.Producer))) := do
  let some slots := writtenOperands? h.groups c.frame.logical c.inputs (·.name) args.toList | return none
  let some row ← h.inputProducers c (slots.map fun (f,e,_) => (f,e)) true | return none
  let graph := bindInputs c row
  let types := c.successResults.toArray.map fun f => f.type.bind (h.calls.formalType? c)
  if (c.typeParams matches [_]) && (row matches [] | [_]) then
    return some (types.map fun t => t.map fun ty => do TypeNet.term (← graph) ty)
  return some (TypeNet.projections graph types)

private def OperandContext.netInputs [MonadLiftT (Except String) m] (c : Callable) (inputs : List (Source.Formal × Expr))
    (outputs : List (Source.Formal × Option String) := []) :
    m (Option (List Core.Ty)) := do
  let some row ← h.inputProducers c inputs | return none
  let group : TypeNet.Build (List TypeNet.Key) := do
    let bindings ← bindInputs c row
    for (f,dst) in outputs do
      let some actual := dst.bind h.calls.storageType? | continue
      let some formal := f.type.bind (h.calls.formalType? c) | continue
      let formal := if actual.isScalar then formal.referent else formal
      TypeNet.destination (← TypeNet.term bindings formal) actual
    return c.typeParams.map fun p => bindings[p]!
  liftM (TypeNet.infer group)

private def fixedPlace : Expr → Bool
  | .name t => !t.isBase10
  | .field .. | .index .. => true
  | _ => false

/-- A predicate can be promoted to an independently selected integer. -/
private def OperandContext.numericKind (e : Expr) (kind : Evidence) : m Evidence := do
  if kind matches .typed then
    -- A completed arithmetic stage cannot be a Boolean operand.
    if let .binary op .. := e then
      if arithmeticOperator op.text then return kind
    else if arithmeticInput e then return kind
    let v ← h.inspect none e
    if v.kind matches .contextual then return .contextual
    if v.spelling?.any h.readsBoolean then return .digits
    if (e matches .call ..) && v.spelling?.all openFields then
      if let some result ← h.network .value e then
        if TypeNet.infer (do return [← result]) matches .ok (some [.boolean]) then return .digits
  return kind

private def OperandContext.evidence (h : OperandContext m) : Expr → m Evidence
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => do
    let left ← h.evidence a
    let x ← h.numericKind a left
    if x matches .typed then return x
    let right ← h.evidence b
    if (left matches .typed) && (right matches .typed) then return left
    return x.join (← h.numericKind b right)
  | .binary {text := ":", ..} _ x | .unary {text := "..", ..} x => h.evidence x
  | e@(.unary _ x) => do
    if negativeAtom e then return .signed
    if arithmeticInput e then return ← h.numericKind x (← h.evidence x)
    return .typed
  | e@(.binary op x y) => do
    unless arithmeticOperator op.text && !predicateSyntax e do return .typed
    Expr.foldInfix arithmeticOperator op x y (fun arg _ => do h.numericKind arg (← h.evidence arg)) fun op _ _ left right => do
      if (left matches .typed) || (IntegerOp.shift? op.text).isSome then return left
      return left.join (← right)
  | e => do
    if fixedPlace e then return .typed
    if let .call t ⟨args⟩ := e then
      if t.floatIntrinsic?.isSome then
        return ← args.attach.foldlM (fun k x => k.join <$> h.evidence x.val) Evidence.floating
    let item ← h.inspect none e
    if item.spelling?.any (!openFields ·) then return item.kind
    let .call t args := e | return item.kind
    let some (c,_) ← h.lexicalCallee? t args.toList | return item.kind
    unless c.onlyResult?.bind (h.calls.formalType? c) matches some (.var _) | some (.ref (.var _)) do return item.kind
    let some worker ← h.network .value e | return item.kind
    return TypeNet.literalEvidence worker item.kind
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

/-- A named family supplies context even while its field types are open.
    Integral literals alone cannot supply a missing constructor type. -/
def OperandContext.unresolved? (xs : List Expr) : m (Option Expr) := do
  if xs.any fixedPlace || !(← xs.anyM h.contextualOperand) then return none
  let mut first := none
  for e in xs do
    let item ← h.inspect (some openArgument) e
    if item.spelling?.any (· != openArgument) then return none
    match item.kind with
    | .typed | .floating => return none
    | .contextual => first := first <|> some e
    | _ => pure ()
  return first

structure OperandWidth where
  kind : Evidence
  literalData : Bool

private def OperandContext.width (e : Expr) : m OperandWidth := do
  if let .binary op _ y := e then
    if fixedPlace y && (IntegerOp.shift? op.text).isNone && (h.declared y).any h.shapes.isInteger then
      return ⟨.typed,false⟩
  else if fixedPlace e || (e matches .boolean ..) then return ⟨.typed,false⟩
  if let some signed := literalSign? e then return ⟨if signed then .signed else .digits,true⟩
  return ⟨← h.evidence e,false⟩

private def Evidence.takesFloat (k : Evidence) := k matches .floating | .contextual
private def Evidence.integer (k : Evidence) := k matches .signed | .digits | .contextual

private def Evidence.width (k : Evidence) := if k matches .signed then "i64" else "word"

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
      if let some formal := h.calls.storageType? target then
        if let some t ← h.borrowedValue? formal e then return (some t,some t)
      if let some scalar := h.scalarLoan? target then
        if ← h.lendsResult e false then return (some target,hint)
        if !choice && h.shapes.isWord scalar && ((← h.width e).kind matches .signed) then
          return (ty,hint)
        return (some scalar,some scalar)
      if h.shapes.isWord target && (choice || (arithmeticInput e && (← h.contextualOperand e))) then
        return (some "word",some "word")
  return (ty,hint)

/-- Whole procedure results need exact slots. Lexical operands can lend
    a shared view before a later operand reads their parents. -/
def inputView? (e : Expr) (ty : String) (context : m (OperandContext m))
    (declared : Expr → m (Option Core.Ty)) : m (Option String) := do
  unless e matches .call {text := "if word", ..} _ do return none
  let h ← context
  let some dst := h.calls.storageType? ty | return none
  unless Callables.viewDescriptor dst do return none
  let source := fun arg => do
    if resultCall arg then return (← h.yieldType? arg).bind h.calls.storageType?
    declared arg
  let some v ← h.calls.heldDescriptor? source e | do
    if let .view false elem := dst then
      let slice := Core.Ty.slice elem
      let lends := fun (arm : Expr) => do
        if arm matches .call {text := "[]", ..} _ then return true
        return ((← h.yieldType? arm).bind h.calls.storageType?).any slice.acceptsWholeLoan
      if ← (lendingArms e []).allM lends then return some (h.calls.spelling slice)
    return some ty
  let shared := v.isExclusiveView && !dst.isExclusiveView && !(lendingArms e []).any resultCall
  let slot := if !shared then v else match v with
    | .view _ elem => .view false elem
    | _ => .bytesOf false v.packedFormat?
  return some (h.calls.spelling slot)

/-- A scalar slot preserves the width and written arguments of a
    computed operand. A call can accept the result hint directly. -/
@[inline] def OperandContext.needsInputSlot (e : Expr) (ty : String) : m Bool := do
  let some carrier := h.shapes.scalar? ty
    | return (e matches .call {text := "if word", ..} _) && (h.scalarLoan? ty).isSome
  if carrier == .boolean || h.shapes.integerCarrier carrier false then return !(e matches .name _)
  if carrier == .word || resultCall e then return false
  return (← h.width e).floatContext e

/-- A predicate can be promoted to an integer selected by a later peer.
    The predicate alone does not decide the integer domain. -/
private def OperandContext.infixWidth (e : Expr) : m OperandWidth := do
  let w ← h.width e
  return {w with kind := ← h.numericKind e w.kind}

/-- Keep each open prefix until a fixed operand supplies its width. -/
def infixWidths (e : Expr) (context : m (OperandContext m)) : m (List OperandWidth) := do
  let .binary op x y := e | return []
  unless arithmeticOperator op.text do return []
  let h ← context
  let seed := fun a => do
    let w ← h.infixWidth a
    return if (w.kind matches .typed) then [] else [w]
  Expr.foldInfix arithmeticOperator op x y (fun a _ => seed a) fun t _ b prev _ => do
    let left :: _ := prev | return []
    if (left.kind matches .typed) || (IntegerOp.shift? t.text).isSome then return left :: prev
    let r ← h.infixWidth b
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
  if e matches .call {text := "if word", ..} _ then
    if let some result ← h.network .value e then
      return (TypeNet.literalEvidence result .typed).integer
  return (← h.width e).kind.integer

inductive IntervalOperands (α : Type) where
  | constants (low high : Nat)
  | values (typed : Bool) (widths : Array (Option String)) (bound : Option α)

private def OperandContext.waitsForPeer (e : Expr) : m Bool := do
  unless (e matches .call ..) || arithmeticInput e do return false
  let some b ← h.network .value e | return false
  return (TypeNet.infer (do return [← b])).toOption.join.isNone

/-- First give each waiting conversion the type supplied by the actual
    operands. Then select the same comparisons as for explicit conversions. -/
def OperandHints.interval (h : OperandHints m α)
    (subject low high : α) (number : α → m String) : m (IntervalOperands α) := do
  let c := h.toOperandContext
  let inputs := #[subject,low,high]
  let args := inputs.map h.term
  let pending ← args.mapM c.waitsForPeer
  unless pending[0]! do
    if let some (lo,hi) ← h.shapes.constantBounds? (h.term low) (h.term high) (number subject) then
      return .constants lo hi
  let row : Array (Option String × Bool) ← inputs.mapIdxM fun i item => do
    if pending[i]! then return (none,false)
    let ty ← number item
    let takes ← if c.defaultInteger ty then c.untypedInteger args[i]! else pure (ty == "bool")
    return (some ty, takes)
  let wanted := if !pending.any id then none else
    h.shapes.commonInteger? (row.filterMap fun (ty,b) => if b then none else ty)
  let types := row.map fun (ty,_) => (ty <|> wanted).getD openArgument
  let receives := row.map Prod.snd
  let peer := h.shapes.intervalPeer? args types receives
  let widths := pending.mapIdx fun i b => if b then wanted else if receives[i]! then peer else none
  let bound := peer.bind fun ty =>
    if !receives[0]! && (h.shapes.widening? types[0]! ty).isSome then none
    else some (if !pending[0]! then subject else if integerAtom (h.term low) then high else low)
  return .values peer.isSome widths bound

/-- A checked conversion evaluates typed operands at their own width.
    Predicates and literal arithmetic can use the receiving slot. -/
def OperandContext.checkedPayload (ty : String) (e : Expr) : m Bool := do
  if !h.shapes.isInteger ty || (e matches .boolean ..) ||
      (predicateSyntax e && (h.shapes.predicateForm? ty).isSome) then return false
  if e matches .binary .. | .unary .. then
    let w ← h.width e
    return !w.kind.integer || ((w.kind matches .signed) && !w.literalData &&
      (h.shapes.integerDomain? ty).any (·.lo ≥ 0))
  if let .call op args := e then
    if op.intrinsic "maskof" then return CodeMask.conditional op args.toList
  return !contextualInteger e

def OperandContext.booleanType? (other : Expr) (peer : m String) (target : m (Option String)) : m (Option String) := do
  if let some sign := literalSign? other then
    return (← target) <|> if sign then some "i64" else none
  if booleanSyntax other then return ← target
  let ty ← peer
  if ty == "bool" then return ← target
  if h.defaultInteger ty then
    let dst ← target
    if dst.any (· != ty) then
      if (← h.width other).kind.integer then return dst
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

def OperandContext.selection? [MonadLiftT (Except String) m]
    (a b : Expr) (left right : m String) (target : Option String := none)
    (ready : Option (String × String) := none) (choice := false) : m (Option String) := do
  if let some ty := target.bind h.shapes.floatName? then return some ty
  let pending ← if ready.isNone then pure true else h.openScalar b
  if pending && (← [a,b].anyM h.peerCandidate) then
    if let some ty ← h.solvePeers [a,b] true target .value choice then
      if h.shapes.isInteger ty (target.all h.shapes.isWord) ||
          (target.isNone && (h.shapes.floatName? ty).isSome) then return some ty
      if h.shapes.boolean ty && target.any h.shapes.isInteger then
        if (← h.untypedInteger a) || (← h.untypedInteger b) then return some ty
  -- A selection has a fixed width. Arithmetic can still widen at this boundary.
  let (a,x) ← match ready with
    | some (name,ty) =>
      if selectionPrefix a then pure (Expr.name (a.site.token name), ty)
      else if ty == "word" || (← h.contextualOperand a) then pure (a, ty)
      else pure (a, ← left)
    | none => pure (a, ← left)
  let y ← right
  if let some ty ← h.integerContext? a b x y target then return (some ty).filter h.shapes.fixedInteger
  -- If neither peer can receive the other, try the declared destination.
  if choice && x != y && (h.shapes.commonInteger? #[x,y]).isNone then
    if let some ty := target.bind (fun t => h.shapes.commonInteger? #[x,y,t]) then return some ty
  return h.shapes.selectionType? a b x y target

@[inline] def OperandContext.infixReceiver [MonadLiftT (Except String) m] (width : OperandWidth) (op : Token) (lhs rhs : Expr)
    (left right : m String) (target : m (Option String))
    (expected : Option String) : m (Option String) := do
  if width.kind matches .typed then return none
  let pending := width.kind matches .contextual
  if pending || (← h.openScalar rhs) then
    let receiver := (← target) <|> expected
    if pending && (IntegerOp.shift? op.text).isSome then return receiver
    -- Two unsigned defaults can use an integer receiver without solving the prefix again.
    if pending || ((width.kind matches .digits) && receiver.any h.shapes.isInteger) then
      let k := (← h.infixWidth rhs).kind
      if (k matches .digits) || (pending && k.integer) then return receiver
    if let some ty ← h.contextualScalar? (.binary op lhs rhs) none (pure receiver) then return some ty
  if extremum op.text then
    let receiver := (← target) <|> expected
    if selectionPrefix lhs then
      if let some ty := receiver.bind h.shapes.floatName? then return some ty
      let y ← right
      if (h.shapes.floatName? y).isSome then return h.shapes.floatPair? (← left) y
    else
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
  -- Plain literals and predicates inherit their peer's width, even for min and max.
  let mixed := x != y && x != "bool" && y != "bool" && !(b matches .literal ..) && !(a matches .literal ..)
  if mixed then
    if let some ty ← h.integerContext? a b x y then return ty
    if extremum op then return (h.shapes.selectionType? a b x y).getD "word"
  return h.shapes.operandType a b x y (mixed && commonArithmetic op)

/-- Explicit loans and choices can require a numeric receiving slot. -/
def needsNumberSlot : Expr → Bool
  | .unary {text := "&", ..} (.name _) => true
  | .call {text := "if word", ..} _ => true
  | _ => false

def OperandContext.choiceType [MonadLiftT (Except String) m] (a b : Expr) (left right : m String) (held : Option Core.Ty) : m String := do
  if let some ty := held then return h.calls.spelling ty
  -- An individual arm can need a type argument from its peer.
  -- Match the two before asking either for an ordinary type.
  if ← [a,b].anyM h.peerCandidate then
    let shared := (← h.lendsResult a false) && (← h.lendsResult b false)
    if let some ty ← h.solvePeers [a,b] true (read := if shared then .hold else .value)
        (choice := true) then return ty
    for e in [a,b] do
      if let some ty := (← h.inspect none e).spelling? then
        if h.aggregate ty && (h.shapes.referent? ty).all (fun r => r.anchor matches .ordinary) then return ty
  let x ← left
  let y ← right
  if x == y then return x
  if let some ty := (h.calls.storageType? x).filter Callables.choiceView then
    liftM (h.calls.checkViewChoice ty y)
  let some (x,y) := h.choiceArms? x y |
    liftM (Except.error (Core.Check.scalarLoanMismatch x y) : Except String String)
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

/-- A declared or independently typed operand, before defaulting literals. -/
def OperandHints.typedPeer? (x : α) : m (Option String) := do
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
  let value := fun ty => (h.shapes.scalarLoan? ty).getD ty
  {h with
    declared := fun e => (h.declared e).map value
    ordinary := fun x => value <$> h.ordinary x}

/-- Lend or widen an operand at its declared precision. -/
private def OperandHints.scalarInput? (c : Callable) (f : Source.Formal) (formal : Core.Ty) (x : α) (complete : Bool) : m (Option String) := do
  let e := h.term x
  if let .unary op _ := e then
    unless arithmeticInput e || (op.text == "&" && (formal.isScalar || h.calls.readsScalar c f complete)) do return none
  let computed := e matches .call .. | .field .. | .index ..
  if let .ref t := formal then
    unless t.isScalar && c.needsContext f e do return none
    return some (h.calls.spelling (if scalarInputSyntax e then t else formal))
  unless scalarRead formal do return none
  let applied := formal.isScalar && f.type.any (·.back == '>')
  let precision := if applied && c.needsContext f e then some (h.calls.spelling formal) else none
  let declared := h.declared e
  let some ty ← if declared.isSome then pure declared
    else if ((computed && applied) || (← h.toOperandContext.lendsResult e)) && !(← h.toOperandContext.contextualOperand e) then
      if (← h.toOperandContext.evidence e) matches .typed then some <$> h.ordinary x else pure none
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
    (destination : Option String := none) (numeric := false) : m OperandType := do
  let scalar : OperandType := ⟨none,.typed⟩
  let source := h.toOperandContext
  let term := h.term ∘ operand
  let place := peers.findSome? (h.declared ∘ term)
  if place.any h.shapes.isScalar && (!numeric || !(← peers.anyM (source.peerCandidate ∘ term))) then return scalar
  let family := place.filter source.aggregate <|> destination
  if family.isNone && (peers matches _ :: _ :: _) then
    if let some ty ← source.solvePeers (peers.map term) numeric then return fixedType ty
    let mut k := Evidence.digits
    for x in peers do
      let e := term x
      unless computedInput e && !arithmeticInput e do k := .typed; continue
      let item ← source.inspect none e
      if let some ty := item.spelling? then
        if source.aggregate ty then return fixedType ty
      k := k.join item.kind
    return ⟨none,k⟩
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
    let peer ← h.aggregatePeer values id (numeric := true)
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
    (c : Callable) (args : List α) (results : List (Option String)) (complete := false) : m (Std.HashMap String String) := do
  let inputs := c.inputs.zip args
  let mut known := #[]
  let mut hints := {}
  for (f,x) in inputs do
    let formal := h.calls.readType? c f
    if let some ty := formal then
      if let some elem ← h.scalarInput? c f ty x complete then hints := hints.insert f.name elem
    if inputs matches [_] then
      if !hints.isEmpty || !c.needsContext f (h.term x) then return hints
      if results.all Option.isNone && !(← h.toOperandContext.contextualOperand (h.term x)) then
        let some ty := formal <|> f.type.bind (h.calls.formalType? c) | return hints
        if ← h.toOperandContext.suppliesShape (h.term x) ty then return hints
  let outputs := if results.any Option.isSome then c.successResults.zip results else []
  if c.frame.member.isNone && inputs.any (fun (f,x) => c.needsContext f (h.term x) || f.type.any (appliedParameter c.typeParams)) then
    let slots := inputs.map fun (f,x) => (f,h.term x)
    if let some args ← h.toOperandContext.netInputs c slots outputs then
      let types := c.typeParams.zip (args.map h.calls.spelling)
      let resolved := {c with typeParams := []}
      for (f,e) in slots do
        if let some ty := f.type.filter (needsTypeArgument c.typeParams) then
          let ty := TypeNames.substitute types ty
          let slot := {f with type := some ty}
          let target := resolved.inputType? h.calls h.shapes e slot (some ty)
          let value ← (h.calls.storageType? ty).elim (pure none) (h.toOperandContext.borrowedValue? · e)
          hints := hints.insert f.name ((value <|> target).getD ty)
      return hints
  let typed := if hints.isEmpty then h else h.valuePeers
  for (param,peers) in h.calls.peerGroups c inputs do
    let some (first,_) := peers.head? | continue
    let destination := outputs.findSome? fun (f,t) =>
      if f.type == some param then t.filter h.calls.aggregateInput else none
    let some width ← typed.scalarInputs c param peers hints destination | continue
    known := known.push (first,width.ty)
    for (f,_) in width.promoted do hints := hints.insert f.name width.ty
  if known.size == c.typeParams.length then return hints
  for (f,x) in inputs do
    if let some ty := hints[f.name]? <|> h.declared (h.term x) then known := known.push (f,ty)
    else if f.type.any (appliedParameter c.typeParams) then
      let offered := f.type.map (TypeNames.substitute (c.typeParams.map (·,openArgument)))
      if let some ty := (← h.toOperandContext.inspect offered (h.term x)).spelling? then
        known := known.push (f,ty)
  known := h.toOperandContext.writtenPeers c known
  for (f,ty?) in outputs do
    if let some ty := ty? then known := known.push (f,ty)
  if known.isEmpty then return hints
  let some (resolved,bindings) := h.calls.substitution? c known #[] | return hints
  for (f,x) in resolved.inputs.zip args do
    let ty := f.type.map (TypeNames.substitute bindings)
    let scalar := (resolved.mode f matches .read | .value) && (ty.bind h.shapes.scalar?).isSome
    if scalar || (!hints.contains f.name && resolved.needsContext f (h.term x)) then
      let slot := {f with type := ty}
      let some target := resolved.inputType? h.calls h.shapes (h.term x) slot (resolved.inputHint slot) | continue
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
  let inputs := proc.inputs.zip (values.map h.term)
  if inputs.any (fun (_,e) => e matches .call ..) then
    if let some bindings ← h.toOperandContext.netInputs proc inputs then return bindings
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
  let result := h.calls.inferredResult? c typed defaults
  if let some ty := c.onlyResult? then
    if result.isNone && needsTypeArgument c.typeParams (unanchored ty) then
      liftM (.error s!"cannot infer '{ty}'. Declare the result type or supply type arguments" : Except String Unit)
  h.resultHint? place capture? result (pure inputs)

end Vive.Surface.Frame
