-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.OperandHints
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.State
import Vive.Surface.Syntax.Equality

namespace Vive.Surface.Frame

variable {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]

structure YieldRole where
  loan : Bool
  onRefusal : Bool := false
  ty? : Option String
  openType? : Option Core.Ty := none

private def openParameter (ty : Option Core.Ty) : Option String := do
  let .var name := (← ty).referent | none
  return name

/-- Planning and emission must agree on the input equations before
    either reader sees a widened destination for a scalar result. -/
private def OperandContext.yieldEvidence (h : OperandContext m) (c : Callable) (args : Array Expr) :
    m (List YieldRole × Option TypeNet.Projections) := do
  let chosen ← h.yieldCall c args.toList
  let refused := Std.HashSet.ofList (chosen.failureResults.map (·.name))
  let results := chosen.successResults
  -- Until an output is known, keep the worker formal in its own scope.
  let formals := if chosen.typeParams.isEmpty || chosen.typeParams == c.typeParams then results else c.successResults
  let roles : List YieldRole := results.zipWith (fun f formal =>
    let hint := chosen.inputHint f
    let ty := if hint.isSome then f.type.bind (h.calls.formalType? chosen)
      else formal.type.bind (h.calls.formalType? c)
    ⟨ty matches some (.ref _),refused.contains f.name,hint,if hint.isNone then ty else none⟩) formals
  unless roles.any (·.ty?.isNone) do return (roles,none)
  let graph ← h.yieldGraph? c args
  let aliases := graph.elim [] (·.aliases)
  if aliases.isEmpty then return (roles,graph)
  let projected := roles.map fun r => Id.run do
    let some formal := r.openType? | return r
    let ty := formal.subst aliases
    if Core.TypeGrowth.isGround ty then
      return {r with ty? := some (h.calls.spelling ty),openType? := none,loan := ty matches .ref _}
    return {r with openType? := some ty}
  return (projected,graph)

def OperandContext.yieldRoles (h : OperandContext m) (c : Callable) (args : Array Expr) : m (List YieldRole) := do
  return (← h.yieldEvidence c args).1

/-- A destination shared with refusal and the fields of a structured
    result keep their declared types on publication. They can fix an
    open parameter before its other scalar occurrences widen. -/
private def OperandContext.fixedResults (h : OperandContext m) (roles : List YieldRole)
    (actual : Nat → m (Option String)) : m (List YieldRole) := do
  let mut fixed : Std.HashMap String Core.Ty := {}
  for role in roles, i in [:roles.length] do
    let some formal := role.openType? | continue
    if !role.onRefusal && (formal matches .var _) then continue
    let some target := (← actual i).bind h.calls.storageType? | continue
    let args := if role.onRefusal then formal.referent.receiverBindings? target.referent
      else formal.receiverBindings? target
    let some args := args | continue
    for (name,t) in args do fixed := fixed.insert name t
  if fixed.isEmpty then return roles
  -- A caller parameter is rigid. Keep it out of the worker's open terms.
  let fields := fixed.toList.filter fun (_,ty) => Core.TypeGrowth.isGround ty
  return roles.map fun r => Id.run do
    let some formal := r.openType? | return r
    let ty := formal.subst fields
    if !Core.TypeGrowth.isGround ty then
      if (Core.TypeGrowth.variables ty).all (fun (p,_) => fixed.contains p) then
        return {r with ty? := some (h.calls.spelling (formal.subst fixed.toList)),openType? := some ty}
      return {r with openType? := some ty}
    return {r with ty? := some (h.calls.spelling ty),openType? := none}

private def productType (t : Core.Ty) :=
  let value := t.referent
  (value matches .named ..) || value.inner?.isSome

/-- A forwarded call or await supplies all positions at once.
    Bind the loans, then copy those that supply scalar values. -/
def OperandContext.yieldRow? (h : OperandContext m) (block : Option BlockValue) (roles : List YieldRole)
    (typeOf : String → m (Option String)) (fresh : String → m String)
    (invoke : Array (Option String) → m (Array String)) (copy : String → String → IntegerRead → m Unit)
    (publish : String → String → m Unit) :
    m (Option (Array String)) := do
  let some (.slots names places join _ inferred) := block | return none
  let actual := fun (i : Nat) => !inferred && names[i]?.any (·.text != "_")
  let roles ← h.fixedResults roles fun i => do
    let ty ← places[i]?.join.bindM typeOf
    if actual i then return ty
    return ty.filter fun t => (h.calls.storageType? t).any productType
  let mut targets := places
  let mut snapshots := #[]
  for i in [:places.size], role in roles do
    let some dst := places[i]! | continue
    if actual i && role.onRefusal then continue
    let ty := (← typeOf dst).getD "word"
    let peer := join.widths[i]?.join.getD ty
    let actual := (role.ty?.map unanchored).getD (if role.loan then "ref<" ++ peer ++ ">" else peer)
    let read := h.shapes.integerRead h.calls.storageType? (some actual) (some ty)
    if h.shapes.isScalar ty && read.implicit then
      targets := targets.set! i (some (← fresh actual))
      snapshots := snapshots.push (i,dst,ty,read)
  -- A destination can back another result. Delay assignments made
  -- only on success until every required scalar read has finished.
  let stage := !inferred && !snapshots.isEmpty
  if stage then
    for i in [:places.size], role in roles do
      let some dst := places[i]! | continue
      -- Preserve the places that also receive results on refusal.
      if role.onRefusal || targets[i]! != some dst then continue
      let ty := (← typeOf dst).getD "word"
      unless (h.calls.resultPlace ty).direct do
        targets := targets.set! i (some (← fresh ty))
  let mut result ← invoke targets
  for (i,dst,ty,read) in snapshots do
    let value ← if stage then fresh ty else pure dst
    copy value result[i]! read
    result := result.set! i value
  if stage then
    for i in [:places.size] do
      let some dst := places[i]! | continue
      publish dst result[i]!
      result := result.set! i dst
  return some result

structure YieldHint where
  ty? : Option String
  loan : Option Bool
  node? : Option TypeNet.Producer := none
  openType? : Option Core.Ty := none
  workerGuard? : Option (Core.Ty → Bool) := none

private def YieldHint.parameter? (hint : YieldHint) := openParameter hint.openType?

private def OperandContext.acceptsWidth (h : OperandContext m) (t : Core.Ty)
    (arms : List (Option TypeNet.Producer)) : Bool :=
  let result := h.calls.yieldType? (some (TypeNet.scalar t) :: arms)
  result.toOption.join.bind h.shapes.scalar? == some t

/-- A typed alternative can hide an unresolved choice. -/
private def OperandContext.nestedWidth? (h : OperandContext m) (e : Expr) (ty : String) : Option Core.Ty := do
  let .call {text := "if word", ..} ⟨[_,a,b]⟩ := e | none
  guard (a.isChoice || b.isChoice)
  let v := (h.shapes.scalarLoan? ty).getD ty
  (h.shapes.scalar? v).filter (·.intDomain?.isSome)

/-- Stream the arm only when the proposed width fits the inner choice. -/
private def OperandContext.matchPeer? (h : OperandContext m) (e : Expr) : m (Option String) := do
  let some ty ← h.yieldType? e | return none
  if let some t := h.nestedWidth? e ty then
    unless h.acceptsWidth t [← h.yieldNetwork? e true] do return none
  return some ty

def OperandContext.yieldHint (h : OperandContext m) (e : Expr) (declared : Nat) (discarded : Bool) : m YieldHint := do
  -- Independently typed single results have already streamed.
  if declared == 1 then return {ty? := none,loan := none,node? := ← h.yieldNetwork? e true}
  -- Decide independence before selecting storage. A view hint can
  -- describe a fresh array whose elements still receive a destination.
  let workerGuard? ← if discarded then h.yieldWorkerGuard? e else pure none
  let scalar := declared != 0
  -- A fresh product contributes its fields even when one arm alone
  -- could determine all of its parameters.
  if let .call t _ := e then
    let fresh := t.text == "[]" || match constructorType? h.shapes h.calls t none with
      | some (_, .named ctor) => ctor.needsInference
      | _ => false
    if fresh then
      if let some node ← h.yieldNetwork? e then
        return {ty? := none,loan := some false,node? := some node,workerGuard?}
  if let some t ← h.yieldType? e then
    let choice := e.isChoice
    if !scalar && choice && (h.calls.storageType? t).any Callables.choiceView then
      if let some infer := h.valueType? then
        let actual ← infer e
        return {ty? := some (unanchored actual),loan := some (h.calls.reborrows actual),workerGuard?}
    let loan ← if choice then h.sharedChoice? e else pure (some (h.calls.reborrows t))
    if choice && loan == some false && h.calls.aggregateInput t then
      if let some node ← h.yieldNetwork? e then
        return {ty? := none,loan,node? := some node,workerGuard?}
    let node? ← if workerGuard?.isSome || scalar && (h.nestedWidth? e t).isSome then h.yieldNetwork? e true else pure none
    return {ty? := some (unanchored t),loan,node?,workerGuard?}
  let loan ← h.sharedChoice? e
  return {ty? := none,loan,node? := ← h.yieldNetwork? e (scalar || loan.isNone),workerGuard?}

def YieldRole.hint (r : YieldRole) : YieldHint :=
  {ty? := r.ty?.map unanchored,loan := some r.loan,openType? := r.openType?}

def OperandContext.yieldHints (h : OperandContext m) (c : Callable) (args : Array Expr)
    (actual : Nat → m (Option String)) : m (Array YieldHint) := do
  let (roles,graph) ← h.yieldEvidence c args
  unless roles.any (·.ty?.isNone) do return roles.toArray.map YieldRole.hint
  let hints := (← h.fixedResults roles actual).toArray.map YieldRole.hint
  let some g := graph | return hints
  return (hints.zip g.nodes).map fun (hint,node?) =>
    if hint.ty?.isSome then hint else {hint with node?}

private def OperandContext.yieldColumn? (h : OperandContext m) (column : List YieldHint) : Except String (Option String) := do
  let shared := column.all (·.loan == some true)
  let value := fun t => (h.shapes.scalarLoan? t).getD t
  let first :: rest := column.filterMap (·.ty?) | do
    let inferred ← liftM (h.calls.yieldType? (column.map (·.node?)) shared)
    if inferred.isNone && !column.isEmpty && (shared || column.all (·.node?.isSome)) then
      liftM (Except.error "Cannot determine a common result type. Specify a result type or a worker type argument." : Except String Unit)
    return if shared then inferred else inferred.map value
  if let some t := h.calls.storageType? first then
    if Callables.choiceView t then
      for other in rest do liftM (h.calls.checkViewChoice t other)
    if t.referent matches .named .. | .array .. then
      unless column.all (·.loan == some (t matches .ref _)) do
        liftM (Except.error mixedAggregateChoice : Except String Unit)
  if shared then
    if let some a := h.shapes.scalarLoan? first then
      for t in rest do
        if let some b := h.shapes.scalarLoan? t then
          unless h.calls.inlineResult a b do
            let loan := fun ty => "ref<" ++ h.calls.nominals.visible ty ++ ">"
            liftM (Except.error (Core.Check.scalarLoanMismatch (loan a) (loan b)) : Except String Unit)
    return some first
  let mut chosen := value first
  for t in rest do
    let next := value t
    if (h.shapes.widening? chosen next).isSome then chosen := next
  if h.shapes.boolean chosen && column.any (·.node?.isSome) &&
      rest.all (fun t => h.shapes.boolean (value t)) then
    let peer := some (TypeNet.scalar .boolean)
    if let some t ← liftM (h.calls.yieldType? (peer :: column.map (·.node?))) then return some t
  return some chosen

/-- A completed ordinary scalar keeps its role. Lower peers of the
    same type immediately. Unresolved terms wait for the final width. -/
def OperandContext.directYield? (h : OperandContext m) (current : Option String) (e : Expr) : m (Option String) := do
  if current == some "word" then return current
  let some ty ← h.matchPeer? e | return none
  if let some prev := current then return if ty == prev then current else none
  return (some ty).filter h.shapes.isScalar

def OperandContext.hasInteger (h : OperandContext m) (places : Array (Option String))
    (typeOf : String → m (Option String)) : m Bool := do
  for place in places do
    if (← place.bindM typeOf).any h.shapes.isInteger then return true
  return false

/-- Use the declared slot for each payload of an exit. An edit worker
    instead forwards the payload to its enclosing frame. -/
def OperandContext.exitSlots? (h : OperandContext m) (ok : Bool) (exits : LogicalExits)
    (editor? : Option EditTarget) (typeOf : String → m (Option String)) (fresh : String → m String) :
    m (Option (Array String × Array (Option String))) := do
  if let some e := editor? then
    let types := (e.types ok).toArray.map fun raw => (h.calls.resultPlace raw).ty
    unless types.any h.shapes.isInteger do return none
    let names := (if ok then e.owner.success else e.owner.failure).toArray
    return some (names,(← types.mapM fresh).map some)
  let slots := (if ok then exits.success else exits.failure).toArray
  let places := slots.map some
  return if ← h.hasInteger places typeOf then some (slots,places) else none

/-- An independently typed operand can go directly into the destination.
    Its type may resolve contextual operands elsewhere in the match. -/
def OperandContext.readyYield? (h : OperandContext m) (target : BlockValue) (es : Array Expr)
    (typeOf : String → m (Option String)) (forward : m (Array YieldHint)) :
    m (Option (BlockValue × Option String)) := do
  let .slots names places join keep inferred := target | return none
  if !join.widths.isEmpty then return some (target,none)
  if names.size < 2 then
    -- A streamed scalar becomes the destination of every later arm.
    -- Keep all the evidence until a fresh discard has been checked.
    if inferred && names[0]?.any (·.text == "_") then return none
    let value := es[0]!
    let current ← places[0]?.join.bindM typeOf
    if inferred then return (← h.directYield? current value).map fun ty => (target,some ty)
    unless current.any h.shapes.isInteger do return some (target,none)
    let some t ← h.matchPeer? value | return none
    let t := (h.shapes.scalarLoan? t).getD t
    let peers := if join.peers.head?.bind (·[0]?.join) == some t then join.peers else #[some t] :: join.peers
    return some (.slots names places {join with peers} keep inferred,none)
  if inferred then return none
  if places.any (·.isNone) then return none
  let slots ← places.mapM (Option.bindM typeOf)
  unless slots.any (·.any h.shapes.isInteger) do return some (target,none)
  let row ← if es.size > 1 then es.mapM h.matchPeer? else do pure ((← forward).map (·.ty?))
  let mut literals := join.literals
  for i in [:row.size] do
    if row[i]!.isNone then
      let some (.literal t n) := es[i]? | return none
      unless slots[i]?.join.any h.shapes.isInteger do return none
      literals := (i,t,n) :: literals
  let peers := if join.peers.head? == some row then join.peers else row :: join.peers
  -- A row supplying every destination excludes narrower peers.
  let join := if row == slots then {join with widths := Array.replicate places.size none, peers := [], literals := []}
    else {join with peers,literals}
  return some (.slots names places join keep false,none)

-- Chains of single-input workers cannot supply a competing width. Predicates
-- still need all numeric constraints before selecting a Boolean worker.
def OperandContext.unaryYield (h : OperandContext m) (target : BlockValue) (arms : List (Delayed α)) : Bool :=
  match target with
  | .slots names _ join _ false => names.size < 2 &&
      (join.peers.isEmpty || join.peers.any fun row => !(row[0]?.join.any h.shapes.boolean)) &&
      arms.all fun a => single a.operands[0]!
  | _ => false
where
  single : Expr → Bool
    | .name .. | .literal .. => true
    | .unary _ x => single x
    | .call t ⟨[x]⟩ => !t.isIntrinsic && single x
    | _ => false

private def OperandContext.columnWidth? (h : OperandContext m) (join : YieldJoin)
    (positions : List Nat) (rows : List (Array YieldHint)) : Option String := do
  let early := positions.flatMap fun i => join.peers.reverse.filterMap (·[i]?)
  let late := positions.flatMap fun i => rows.filterMap (·[i]?)
  -- A streamed numeral still needs a peer width. Fully typed columns can publish directly.
  let numeral := early.contains none
  guard (numeral || rows.isEmpty || late.any (·.ty?.isNone))
  let known := early.filterMap id ++ late.filterMap (·.ty?)
  let values := known.toArray.map fun t => (h.shapes.scalarLoan? t).getD t
  let nodes := late.map YieldHint.node?
  let nodes := if numeral then some (TypeNet.number false) :: nodes else nodes
  -- Nested choices can supply bool. Never use a numeric default as a peer.
  if values.isEmpty then return ← (h.calls.yieldType? nodes).toOption.join.filter h.shapes.boolean
  let width ← if values.all h.shapes.boolean then some "bool" else h.shapes.commonInteger? values
  if nodes.all Option.isNone then return width
  let some t := h.shapes.scalar? width | return width
  guard (h.acceptsWidth t nodes)
  return width

/-- A numeral is unchanged by widening. Check its original site
    against the selected width even if all the arms were streamed. -/
def OperandContext.outsidePeer? (h : OperandContext m) (join : YieldJoin) (arity : Nat) : Option (Token × String) := Id.run do
  let domains := (Array.range arity).map fun i =>
    let ty? := join.widths[i]?.getD (h.columnWidth? join [i] [])
    ty?.bind fun ty => (h.shapes.integerDomain? ty).map (ty,·)
  for (i,t,n) in join.literals.reverse do
    if let some (ty,d) := domains[i]?.join then
      unless d.contains (.ofNat n) do return some (t,s!"'{n}' is outside {h.calls.nominals.visible ty}")
  return none

/-- A product fixes its type arguments even when its place is inferred.
    Resolve the shared fields before grouping open scalar positions. -/
private def OperandContext.structuredRows (h : OperandContext m)
    (arity : Nat) (rows : List (Array YieldHint)) (places : Array (Option String)) (inferred : Bool) : Except String (List (Array YieldHint)) := do
  let product := fun (r : YieldHint) => r.openType?.any productType
  unless rows.any (·.any product) do return rows
  let positions := (List.range arity).filter fun i => rows.any fun row => row[i]?.any product
  let slot := fun (i : Nat) => do
    if let some t := places[i]?.join.bind h.calls.storageType? then return ← TypeNet.known t
    let column : List YieldHint := rows.filterMap (·[i]?)
    if let some t := (column.findSome? (·.ty?)).bind h.calls.storageType? then return ← TypeNet.known t
    TypeNet.retain do
      let k ← TypeNet.fresh
      for node in column.filterMap (·.node?) do TypeNet.link k (← node)
      return k
  let group : TypeNet.Build (List TypeNet.Key) := do
    let slots ← positions.mapM slot
    let mut peers := []
    for row in rows do
      let mut args : TypeNet.Bindings := {}
      for formal in row.toList.filterMap (·.openType?) do
        for (name,_) in Core.TypeGrowth.variables formal do
          unless args.contains name do args := args.insert name (← TypeNet.fresh)
      for i in positions, key in slots do
        if let some formal := row[i]?.bind (·.openType?) then
          TypeNet.link key (← TypeNet.term args formal)
      for hint in row, i in [:arity] do
        if let some k := hint.parameter?.bind (args[·]?) then peers := (i,k) :: peers
    -- A fixed field can widen separately at each scalar position.
    -- Unsettled fields still share a key when these positions join.
    let promoted ← peers.mapM fun (i,k) => do return (i,← TypeNet.retain (pure k))
    let mut supplied : Std.HashMap Nat TypeNet.Key := {}
    for (i,k) in promoted do
      let peer ← if let some other := supplied[i]? then pure other else do
        -- Resolve the alternatives of this column before linking any worker's
        -- parameter. A predicate can stand beside an integer without fixing it.
        let mut value ← TypeNet.fresh
        for hint in rows.filterMap (·[i]?) do
          let ty := hint.ty?.bind h.calls.storageType?
          let peer := ty.map (fun t => TypeNet.scalar t.referent) <|> hint.node?.map TypeNet.scalarValue
          if let some p := peer then value ← TypeNet.alternative (!inferred) value (← p)
        pure value
      supplied := supplied.insert i (← TypeNet.alternative (!inferred) k peer)
    -- A conversion needs its destination before unrelated fields close.
    let receivers := (List.range places.size).filterMap fun i => do
      let k ← supplied[i]?
      let dst ← places[i]!.bind h.calls.storageType?
      return (k,dst.referent)
    TypeNet.resultReceivers receivers
    return slots
  let some types ← TypeNet.infer group
    | throw "Cannot determine common result fields. Specify a result type or a worker type argument."
  let mut shapes := Array.replicate arity none
  for i in positions, t in types do shapes := shapes.set! i (some t)
  rows.mapM fun (row : Array YieldHint) => do
    let mut fields := []
    for r in row, shape in shapes do
      if let (some formal, some ty) := (r.openType?,shape) then
        fields ← Core.Check.inferCallBinding "match" fields formal ty
    if fields.isEmpty then return row
    return row.map fun (hint : YieldHint) => Id.run do
      let some formal := hint.openType? | return hint
      let ty := formal.subst fields
      unless (Core.TypeGrowth.variables formal).all (fun (p,_) => (fields.lookup p).isSome) do return hint
      return {ty? := some (h.calls.spelling ty),loan := hint.loan}

/-- Solve before allocating storage. A declared position records only
    a narrower computing width; a fresh one records its complete type. -/
private def OperandContext.yieldPlan (h : OperandContext m) (arity : Nat) (join : YieldJoin)
    (rows : List (Array YieldHint)) (receivers : Array (Option String)) (inferred : Bool) :
    Except String (List (Array YieldHint) × Array (Option String)) := do
  let rows ← if inferred || receivers.any Option.isNone then h.structuredRows arity rows receivers inferred
    else pure rows
  let repeated := rows.any fun row => !Vive.allDistinct (row.toList.filterMap (·.parameter?))
  let mut linked : Std.HashMap Nat (Option String × Option String) := {}
  if repeated then
    let groups ← TypeNet.columnGroups arity (rows.map fun row => row.map (·.parameter?))
    for indices in groups do
      let width := h.columnWidth? join indices rows
      let mut slot := width
      if slot.isNone && (inferred || indices.any (fun i => receivers[i]?.join.isNone)) then
        if !inferred then
          if let dst :: others := indices.filterMap (fun i => receivers[i]?.join) then
            if h.shapes.isInteger dst && others.all (h.calls.inlineResult dst) then slot := some dst
        if slot.isNone then
          let column := indices.flatMap fun i => rows.filterMap (·[i]?)
          slot ← h.yieldColumn? column
      for i in indices do linked := linked.insert i (width,slot)
  let supplied := fun (i : Nat) =>
    match linked[i]? with
    | some (width,_) => width
    | none => h.columnWidth? join [i] rows
  let newSlot := fun (i : Nat) => do
    let column := rows.filterMap (·[i]?)
    let hints := match linked[i]?.bind Prod.snd with
      | none => column
      | some t =>
        let ty := (h.shapes.scalarLoan? t).getD t
        column.map fun hint =>
          if hint.parameter?.isNone then hint else
            {hint with ty? := some (if hint.loan == some true then "ref<" ++ ty ++ ">" else ty)}
    h.yieldColumn? hints
  let mut types := #[]
  for i in [:arity] do
    if let some dst := receivers[i]?.join then
      let width := if h.shapes.isInteger dst then
        (supplied i).filter fun ty => (h.shapes.widening? ty dst).isSome
        else none
      types := types.push width
    else types := types.push (← newSlot i)
  return (rows,types)

/-- Reconstruct a discarded result from the worker's inputs and the
    parameters fixed by retained results. No other arm supplies this slot. -/
private def YieldHint.independent? (hint : YieldHint) (fields : Core.TypeBindings.Env) : Option Core.Ty := do
  if let some formal := hint.openType? then
    if (Core.TypeGrowth.variables formal).all (fun (p,_) => (fields.lookup p).isSome) then
      return formal.subst fields
  let node ← hint.node?
  let graph : TypeNet.Build (List TypeNet.Key) := do
    let k ← node
    if let some formal := hint.openType? then
      let mut args : TypeNet.Bindings := {}
      for (p,_) in Core.TypeGrowth.variables formal do
        unless args.contains p do
          let key ← (fields.lookup p).elim TypeNet.fresh TypeNet.known
          args := args.insert p key
      TypeNet.link k (← TypeNet.term args formal)
    return [k]
  let some [ty] := (TypeNet.infer graph).toOption.join | none
  return ty

/-- An implementation can edit, refuse or dispatch on a type even with
    no visible edit input. Keep the ordinary join for storage, but require
    the same worker selection without evidence from discarded columns. -/
private def OperandContext.checkDiscarded (h : OperandContext m) (names : Array Token) (join : YieldJoin)
    (rows planned : List (Array YieldHint)) (receivers types : Array (Option String)) (inferred : Bool) :
    Except String Unit := do
  unless rows matches _ :: _ :: _ do return
  let hidden := (List.range names.size).filter fun i => names[i]!.text == "_"
  let explain := fun (i : Nat) => s!"Discarded result {i+1} would select a worker type from another match arm. Specify type arguments on the worker or assign inside each arm of a statement match."
  for row in rows do
    for i in hidden do
      let some check := row[i]?.bind (·.workerGuard?) | continue
      let some dst := types[i]!.bind h.calls.storageType? | throw (explain i)
      unless check dst do throw (explain i)
  -- A forwarded result can also obtain evidence from retained columns.
  let openResult := fun (r : YieldHint) => r.ty?.isNone && r.openType?.isSome
  let some first := hidden.find? (fun i => rows.any fun row => row[i]?.any openResult) | return
  let retained : List (Array YieldHint) := rows.map fun row => row.mapIdx fun i r =>
    if names[i]?.any (·.text == "_") then {ty? := none,loan := none} else r
  let (solved,widths) ← (h.yieldPlan names.size join retained receivers inferred).mapError (fun _ => explain first)
  for row in rows, named in solved, selected in planned do
    unless hidden.any (fun i => row[i]?.any openResult) do continue
    let mut fields := []
    for r in row, peer in named, i in [:names.size] do
      if names[i]!.text == "_" then continue
      let some formal := r.openType? | continue
      let some ty := (peer.ty? <|> widths[i]! <|> receivers[i]?.join).bind h.calls.storageType? | continue
      fields ← (Core.Check.inferCallBinding "match" fields formal.referent ty.referent).mapError (fun _ => explain first)
    for i in hidden do
      let some hint := row[i]?.filter openResult | continue
      -- A linked field can fix a narrower worker before the scalar
      -- result widens into its common destination.
      let worker := selected[i]?.bind (·.ty?)
      let some actual := (worker <|> types[i]!).bind h.calls.storageType? | throw (explain i)
      unless (hint.independent? fields).map Core.Ty.referent == some actual.referent do throw (explain i)

def OperandContext.yieldBindings (h : OperandContext m) (target : BlockValue)
    (rows : List (Array YieldHint)) (fresh : String → m String) (typeOf : String → m (Option String))
    (label : m String) : m BlockValue := do
  let .slots names places join keep inferred := target | return target
  if inferred then
    if let some src := places[0]?.join then
      let some old ← typeOf src | return target
      let some new ← liftM (h.yieldColumn? ({ty? := some old,loan := some false} :: rows.filterMap (·[0]?))) | return target
      let some d := h.shapes.widening? old new | return target
      let dst ← fresh new
      let next ← label
      return .slots names #[some dst] {join with target := .jump next, promotion? := some (d,dst,src)} keep inferred
  let receivers ← if inferred then pure #[] else places.mapM (Option.bindM typeOf)
  let (planned,types) ← liftM (h.yieldPlan (max names.size places.size) join rows receivers inferred)
  if (inferred || names.size > 1) && names.any (·.text == "_") then
    liftM (h.checkDiscarded names join rows planned receivers types inferred)
  if inferred then return .slots names (← types.mapM (fun ty => ty.mapM fresh)) join keep true
  let mut slots := places
  let mut widths := types
  for i in [:places.size] do
    if places[i]!.isNone then
      slots := slots.set! i (← types[i]!.mapM fresh)
      widths := widths.set! i none
  return .slots names slots {join with widths} keep false

/-- Follow the base of a projected loan, independently of its coordinates. -/
private def projectedCall? : Expr → Option Expr
  | .field src .. | .index src .. | .window src .. | .unary {text := "&", ..} src =>
    if src matches .call .. then some src else projectedCall? src
  | _ => none

/-- A result conflict can also prevent its owners from sharing a slot.
    Prefer the incompatible referent when an arm fixes its own type. -/
private def rejectOwners (h : OperandHints m Expr) (e : Expr) (result : String) : m Unit := do
  if let some x := (h.calls.storageType? result).filter Core.Check.mayLendScalar then
    for arm in lendingArms e [] do
      let some y := (← h.typedPeer? arm).bind h.calls.storageType? | continue
      if x != y && Core.Check.mayLendScalar y then
        let error := Core.Check.typeMismatch {name := "selected loan", ty := y} x
        liftM (Except.error error : Except String Unit)
  liftM (Except.error unevenOwners : Except String Unit)

private abbrev OwnerUses := List (List (OwnerInput × String))

/-- Collect the fresh owners on which the borrowed result depends. -/
private partial def loanInputs (h : OperandHints m Expr)
    (resolve : Expr → m (Option (Callable × List Expr)))
    (term : Expr) (result : String) (acc : OwnerUses) :
    StateT (List Site) m OwnerUses := do
  if let .call {text := "if word", ..} ⟨[_,a,b]⟩ := term then
    let left ← loanInputs h resolve a result []
    let right ← loanInputs h resolve b result []
    unless left.length == right.length do liftM (rejectOwners h term result)
    modify (term.site :: ·)
    return left.zipWith (· ++ ·) right ++ acc
  let slices : Callables.InputViews := {calls := h.calls}
  if let some src := projectedCall? term then
    return ← loanInputs h resolve src (unanchored (← h.ordinary src)) acc
  let some (c,actuals) ← resolve term | return acc
  let calls := h.calls
  let parents := calls.resultLenders c
  let mut grants := acc
  let mut hints := none
  for f in c.inputs, arg in actuals do
    unless parents.contains f.name && ((arg matches .call ..) || (projectedCall? arg).isSome) do continue
    -- A reference relay can copy a field or element. When its result
    -- supplies a slice, resolve the projection before that conversion.
    let forwards := (c.inputs matches [_]) && f.type == (c.successResults.head?.bind (·.type)).map unanchored &&
      (!(arg matches .field .. | .index ..) || calls.reborrows result || !f.type.any calls.reborrows)
    if !forwards && hints.isNone && !c.typeParams.isEmpty then hints := some (← h.nestedHints c actuals [some result])
    let fixed := f.type.filter fun ty => !needsTypeArgument c.typeParams ty
    let target := if forwards then some result else hints.bind (fun widths => widths[f.name]?) <|> fixed
    let infer : m String := do
      let some hint := target | return unanchored (← h.ordinary arg)
      let some ty := calls.storageType? hint | return unanchored (← h.ordinary arg)
      if (TypeNet.windowElement? ty).isSome then
        let (source,_) ← h.toOperandContext.inputReceiver c arg f (some hint)
        return unanchored (source.getD hint)
      let loan ← h.toOperandContext.lendsResult arg false
      if loan != (ty matches .ref _) then
        return calls.spelling (if loan then .ref ty else ty.referent)
      return unanchored hint
    let kind ← infer
    if calls.reborrows kind || slices.slice kind then
      grants ← loanInputs h resolve arg kind grants
    else if !calls.canForget h.shapes kind then
      grants := [((arg.site,f.name),kind)] :: grants
  return grants

/-- Match the actual acquisitions of the first yield to the inputs
    that can lend to its result, including either arm of a nested choice. -/
def OperandHints.lendingSteps (h : OperandHints m Expr)
    (resolve : Expr → m (Option (Callable × List Expr))) (e : Expr) (ty : String)
    (since : Nat) (steps : List Close) : m (List Close) := do
  let (owners,_) ← (loanInputs h resolve e (unanchored ty) []).run []
  return (steps.takeWhile (·.id > since)).filter fun step =>
    owners.any fun uses => uses.any (·.1.1 == step.site)

def Callables.selectsLender (s : Callables) (ty : String) : Bool :=
  s.reborrows ty || (ty != "word" && (s.storageType? ty).any fun t => (t matches .slice _) || t.readsOctets)

/-- Match backing owners in acquisition order across the arms. -/
def OperandHints.choiceLenders? (h : OperandHints m Expr) (prior : Option ChoiceLenders)
    (e : Expr) (out ty : String) (resolve : Expr → m (Option (Callable × List Expr)))
    (fresh : String → m String) (homes : OwnerSlots := []) :
    m (Option ChoiceLenders) := do
  if prior.any (·.result == out) then return prior
  let slice := !ty.contains '@' && ({calls := h.calls} : Callables.InputViews).slice ty
  unless h.calls.reborrows ty || slice do return some ⟨out,[],[]⟩
  let ty := unanchored ty
  if let some p := prior then
    if p.nested.contains e.site then return some {p with result := out}
  let (owners,nested) ← (loanInputs h resolve e ty []).run []
  if owners.isEmpty then return if slice then some ⟨out,[],nested⟩ else none
  if !homes.isEmpty && homes.length != owners.length then return none
  let mut inputs := []
  let mut ps := homes
  for uses in owners.reverse do
    let kind := ps.head?.map Prod.fst |>.getD uses.head!.2
    let same := uses.all (·.2 == kind)
    unless same || uses.all (fun (_,t) => h.calls.inlineResult t kind) do
      if homes.isEmpty then rejectOwners h e ty
      return none
    let slot ← ps.head?.elim (fresh kind) (fun p => pure p.2)
    ps := ps.drop 1
    for (k,t) in uses do
      let alias? := if same then none else some (TypeNames.storageName h.calls.parameters t)
      inputs := (k,OwnerGrant.mk slot alias?) :: inputs
  return some ⟨out,inputs,nested⟩

end Vive.Surface.Frame
