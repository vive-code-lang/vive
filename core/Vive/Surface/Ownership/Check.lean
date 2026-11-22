-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Ownership.Iteration
import Vive.Surface.Elaboration.Templates
import Vive.Surface.Profiles.Facts
import Vive.Surface.Profiles.FailureScopes

namespace Vive.Surface.Ownership

/-- A capability for one direct full-match scrutinee, never its operands or arms. -/
private structure IterationAcquire where
  site : Site
  producer : String
  owner : Ty
  deriving Inhabited

/-- A checked direct stored call replaces one original named duty. The permit
    is local to the full match; it grants no binding or helper permission. -/
private structure IterationTransition where
  site : Site
  producer : String
  source : Site
  result : Ty
  deriving Inhabited

private structure Walk where
  path : String
  model : Model
  fn : FunctionDecl
  result : Ty
  checked : Option CheckedFunction := none
  scalarMatchSites : Std.HashSet (Nat × Nat) := {}
  compoundScopes : Bool := false
  compoundCountScopes : Bool := false
  compoundCountBody : Bool := false
  expected : List Duty := []
  loops : Option (List Duty) := none
  /-- Only an outermost loop BODY can request an iteration-local acquisition. -/
  iterationBody : Bool := false
  iterationFamily : Option String := none
  directAcquires : Std.HashSet String := {}
  storedTransitions : Std.HashSet String := {}
  phasePermission : Iteration.Permission := {}
  iterationAcquire : Option IterationAcquire := none
  ownerLimit : Nat := 4
  selected : Bool := false
  authored : Std.HashSet String := {}
  acquires : Std.HashSet String := {}
  produces : Std.HashSet String := {}
  terminals : Std.HashSet String := {}
  retainedPairs : Std.HashSet String := {}
  retainedForward : Option Signatures.RetainedPairForward := none
  residentAcquire : Option (Prod Nat Nat) := none
  activeResident : Option ResidentSite := none
  deriving Inhabited

/-- Keep full Walk reconstruction outside the recursive StateT workers.
    These helpers change compiler code structure, not ownership predicates. -/
@[noinline] private def withIterationAcquire (c : Walk) (permit : Option IterationAcquire) : Walk :=
  {c with iterationAcquire := permit}

@[noinline] private def loopHeaderWalk (c : Walk) (flow : List Duty) (isWhile : Bool) : Walk :=
  if isWhile then
    {c with loops := some flow, iterationBody := false, iterationAcquire := none, compoundCountBody := false}
  else {c with compoundCountBody := false}

@[noinline] private def loopBodyWalk (c : Walk) (flow : List Duty) (isCount : Bool) : Walk :=
  {c with loops := some flow, iterationBody := c.loops.isNone, iterationAcquire := none, compoundCountBody := isCount && c.loops.isNone}

@[noinline] private def expectedWalk (c : Walk) (expected : List Duty) : Walk :=
  {c with expected}

private structure Local where
  token : Token
  type : Ty
  deriving Inhabited

private abbrev Locals := Std.HashMap String Local
private abbrev Check := StateT FunctionPlan (Except String)

private def problem (c : Walk) (s : Site) (message : String) (code := "S_RESOURCE") : Check α :=
  liftM <| failAt c.path s code message

private def exprTy (c : Walk) (locals : Locals) (e : Expr) : Ty := Id.run do
  if let some item := c.checked.bind (fun f => f.exprs[e.site.key]?) then return item.type
  match e with
  | .name t => return (locals[t.text]?.map (·.type)).getD (.named "")
  | .call t _ =>
    if let some sig := c.model.types.signatures[t.text]? then return sig.result
    return .named t.text
  | .propagate _ x => if let .result ok _ := exprTy c locals x then return ok else return .named ""
  | _ => return .named ""

private def takeDuty (c : Walk) (s : Site) (live : List Duty) (identity : DutyId) : Check (List Duty) := do
  let some atName := live.find? (fun d => d.identity == identity)
    | problem c s "owner is unavailable or already consumed"
  let some top := live.find? (fun d => !d.retained || d.identity == atName.identity)
    | problem c s "owner is unavailable or already consumed"
  if top.identity != identity then problem c s "consume the innermost live owner first"
  return live.filter (fun d => d.identity != atName.identity)

private def takeNamed (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : Check (List Duty) := do
  let .name t := e | problem c e.site "move requires a named owner"
  let some v := ls[t.text]? | problem c t.toSite "owner is unavailable or already consumed"
  takeDuty c t.toSite live (.inl v.token.toSite.key)

/-- Core retention is separate from Source borrowed inputs. Callers require
    local owners; only an exact certified forwarding site may use its formals. -/
private def checkRetainedPair (c : Walk) (locals : Locals) (live : List Duty)
    (params : Array (Prod String Ty)) (args : Array Expr) (target : Token) : Check Unit := do
  let site := target.toSite
  let forwarding := c.retainedForward.filter (fun fact => fact.target == target.text && fact.site == site.key)
  unless params.size == 2 && args.size == 2 do
    problem c site "two-owner calls require exactly two named local owners"
  let mut seen : List DutyId := []
  for (((_,ty),arg),i) in (params.zip args).zipIdx do
    let .name name := arg | problem c arg.site "two-owner arguments must name local owners"
    let some actualBinding := locals[name.text]? | problem c name.toSite "owner is unavailable or already consumed"
    let identity : DutyId := .inl actualBinding.token.toSite.key
    let some duty := live.find? (fun d => d.identity == identity)
      | problem c name.toSite "owner is unavailable or already consumed"
    let permitted := match forwarding with
      | none => !duty.retained
      | some fact => duty.retained && fact.origins[i]? == some actualBinding.token.toSite.key
    unless permitted && duty.operand.isNone && duty.ty == ty &&
        c.model.types.isResource duty.ty &&
        (c.model.types.resources[duty.ty.spelling]?).any Option.isSome do
      problem c name.toSite "two-owner calls require locally owned ordinary duties"
    if seen.contains identity then problem c name.toSite "two-owner edit arguments must be distinct"
    seen := identity :: seen

/-- Checked nominal identity, not physical layout or spelling resemblance,
    permits this one otherwise unnamed taking operand. -/
private def operandTemp? (c : Walk) (outer : Token) (index : Nat) (formal : Ty)
    (mode : ParamMode) (arg : Expr) : Option OperandTemp := do
  guard (mode == .take && storedNamedOwner c.model.types formal)
  let .call inner _ := arg | none
  let checked ← c.checked
  let outerInfo ← checked.exprs[outer.toSite.key]?
  let some (.procedure outerName) := outerInfo.call | none
  guard (outerName == outer.text)
  let info ← checked.exprs[arg.site.key]?
  let some (.procedure producer) := info.call | none
  guard (producer == inner.text && info.type == formal)
  let signature ← c.model.types.signatures[producer]?
  guard (signature.result == formal)
  return {identity := (outer.toSite.key,index), source := arg.site, ty := formal, producer}

/-- Only declared all-scalar named sums extend the enclosing publication
    boundary. Missing names, records and general copyability grant nothing. -/
@[noinline] private def iterationResultAllowed (types : TypeEnv) (result : Ty) : Bool := Id.run do
  if types.isScalar result then return true
  match result with
  | .result good bad => return types.isScalar good && types.isScalar bad
  | .named name =>
    let some arms := types.sums[name]? | return false
    return arms.all (fun (_,fields) => fields.all types.isScalar)
  | _ => return false

/-- This grants only a checked ordinary acquisition's direct match. It does
    not relax transitive helper acquisition, stored bindings or loop headers. -/
@[noinline] private def iterationMatchAcquire? (c : Walk) (live : List Duty) (e : Expr) : Option IterationAcquire := Id.run do
  -- Explicit early returns keep these checks out of an Option guard/bind
  -- continuation during bounded compilation; admission predicates stay exact.
  unless c.iterationBody do return none
  let some entry := c.loops | return none
  unless entry.isEmpty && live.isEmpty do return none
  let some checked := c.checked | return none
  unless checked.params.all (fun (_,ty) => c.model.types.isScalar ty) do return none
  unless c.fn.params.all (fun p => p.mode == .value) do return none
  if checked.effects.contains "spawn" then return none
  unless iterationResultAllowed c.model.types c.result do return none
  let .call target _ := e | return none
  unless c.directAcquires.contains target.text do return none
  let some info := checked.exprs[e.site.key]? | return none
  unless info.call == some (.procedure target.text) do return none
  let some sig := c.model.types.signatures[target.text]? | return none
  unless info.type == sig.result do return none
  let .result owner error := sig.result | return none
  let .named family := owner | return none
  unless (c.iterationFamily == some family || c.phasePermission.resources.contains family) &&
      c.model.types.isScalar error do return none
  unless (c.model.types.resources[family]?).any Option.isSome do return none
  unless sig.params.all (fun (_,ty) => c.model.types.isScalar ty) &&
      sig.modes.size == sig.params.size && sig.modes.all (· == .value) do return none
  return some {site := e.site, producer := target.text, owner}

/-- Preliminary count shapes grant nothing here. The Pipeline supplies only
    actual checked stored-provider identities; taking the original named duty
    and the selected owner-first arm shape are checked independently. -/
@[noinline] private def iterationMatchTransition? (c : Walk) (ls : Locals)
    (live : List Duty) (e : Expr) : Option IterationTransition := Id.run do
  unless c.iterationBody do return none
  let some entry := c.loops | return none
  unless entry.isEmpty do return none
  let [duty] := live | return none
  let .named family := duty.ty | return none
  unless !duty.retained && duty.policy.isNone &&
      duty.operand.isNone do return none
  let some checked := c.checked | return none
  unless checked.params.all (fun (_,ty) => c.model.types.isScalar ty) &&
      c.fn.params.all (fun p => p.mode == .value) do return none
  if checked.effects.contains "spawn" then return none
  unless iterationResultAllowed c.model.types c.result do return none
  let .call target args := e | return none
  unless c.storedTransitions.contains target.text ||
      c.phasePermission.transfers.contains target.text do return none
  let some info := checked.exprs[e.site.key]? | return none
  unless info.call == some (.procedure target.text) do return none
  let some sig := c.model.types.signatures[target.text]? | return none
  unless info.type == sig.result && args.size == sig.params.size &&
      sig.modes.size == sig.params.size && !args.isEmpty do return none
  unless sig.params[0]?.any (fun p => p.2 == .named family) &&
      sig.modes[0]? == some .take do return none
  for i in [1:sig.params.size] do
    unless c.model.types.isScalar sig.params[i]!.2 && sig.modes[i]? == some .value do return none
  let .name name := args[0]! | return none
  let some original := ls[name.text]? | return none
  unless original.type == .named family && duty.identity == .inl original.token.toSite.key do return none
  let .named result := sig.result | return none
  if let some fact := c.phasePermission.transfers[target.text]? then
    unless fact.input == duty.ty && fact.result == sig.result do return none
    return some {site := e.site, producer := target.text, source := original.token.toSite, result := sig.result}
  unless c.iterationFamily == some family do return none
  unless storedNamedOwner c.model.types sig.result do return none
  let some arms := c.model.types.sums[result]? | return none
  unless !arms.isEmpty && arms.all (fun (_,fields) =>
      fields.size ≤ 2 && fields[0]? == some (.named family) &&
      (fields.extract 1 fields.size).all c.model.types.isScalar) do return none
  return some {site := e.site, producer := target.text, source := original.token.toSite, result := sig.result}

/-- Keep the per-call capability check opaque to recursive worker inlining. -/
@[noinline] private def permitsIterationAcquire (permit : Option IterationAcquire)
    (direct : Std.HashSet String) (target : Token) (sig : FunctionType) (after : List Duty) : Bool :=
  permit.any fun p => p.site.key == target.toSite.key && p.producer == target.text &&
    after.isEmpty && direct.contains target.text && (match sig.result with
      | .result owner _ => owner == p.owner
      | _ => false)

private def propagateExit (c : Walk) (s : Site) (live : List Duty) : Check Unit := do
  if sameState live c.expected then return
  unless live.all (fun d => d.policy.isSome) && c.expected.isEmpty do
    problem c s "propagation can abandon a live owner; finalize explicitly first"
  modify fun p => {p with failures := p.failures.insert s.key ⟨cleanupOrder live⟩}

private def width (model : Model) (ty : Ty) : Nat :=
  if model.types.isResource ty || (model.types.isRecord ty && model.linear ty) then 1
  else (model.types.alternatives ty).foldl (fun w arm => max w (arm.2.filter model.linear).size) 0

private def remember (c : Walk) (s : Site) (live : List Duty) (result : Ty) (helper : Bool) : Check Unit := do
  if c.selected && ((live.foldl (fun n d => n + width c.model d.ty) 0 + width c.model result > 1) || helper) then
    modify fun p => {p with profileViolation := p.profileViolation <|> some s}

private def closure (incoming : Std.HashMap String (Array String)) (seeds : Std.HashSet String) : Std.HashSet String := Id.run do
  let mut marked := seeds
  let mut pending := seeds.toList
  while !pending.isEmpty do
    let called := pending.head!; pending := pending.tail!
    for caller in incoming.getD called #[] do
      if !marked.contains caller then marked := marked.insert caller; pending := caller :: pending
  return marked

private partial def eval (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : Check (List Duty) := do
  match e with
  | .name t =>
    if let some v := ls[t.text]? then
      if c.model.types.residents.contains v.type.spelling then
        problem c t.toSite "a resident may only be used by its lexical value projection"
      if c.model.linear v.type then
        unless live.any (fun d => d.identity == .inl v.token.toSite.key) do
          problem c t.toSite "owner is unavailable or already consumed"
    return live
  | .matchValue t value arms =>
    let some checked := c.checked
      | problem c t.toSite "resource scalar matches require checked ownership metadata" "S_UNSUPPORTED"
    unless c.scalarMatchSites.contains t.toSite.key do
      problem c t.toSite "resource scalar matches require checked expression purity" "S_UNSUPPORTED"
    -- FailureScopes validates policy admission; exact sameState below keeps
    -- each policy intact, and the scalar emitter restores the complete scopes.
    let ordinary := live.all fun d =>
      !d.retained && d.operand.isNone &&
        c.model.types.isResource d.ty &&
        (c.model.types.resources[d.ty.spelling]?).any Option.isSome
    unless ordinary do
      problem c t.toSite "scalar matches preserve only admitted local finalizable owners" "S_UNSUPPORTED"
    let some result := checked.exprs[t.toSite.key]?
      | problem c t.toSite "resource scalar match result metadata is missing" "S_UNSUPPORTED"
    let some input := checked.exprs[value.site.key]?
      | problem c value.site "resource scalar match scrutinee metadata is missing" "S_UNSUPPORTED"
    let variants := c.model.types.alternatives input.type
    let record := copyableRecordShape c.model.types result.type
    let outcome := copyableOutcomeShape c.model.types result.type
    unless (c.model.types.isScalar result.type || record || outcome) && c.model.types.isOutcome input.type &&
        !variants.isEmpty && variants.all (fun a => a.2.all (copyableMatchField c.model.types)) do
      problem c t.toSite "resource matches require a closed copyable result and scalar or validated record payloads" "S_UNSUPPORTED"
    let scopedCompound := c.compoundScopes || (c.compoundCountScopes && c.compoundCountBody)
    if (record || outcome) && live.any (fun duty => duty.policy.isSome) && !scopedCompound then
      let shape := if record then "record" else "outcome"
      problem c t.toSite (shape ++ " match sites require ordinary policy-free local owners") "S_UNSUPPORTED"
    let entry ← eval c ls live value
    unless sameState live entry do problem c value.site "scalar match scrutinee changes owner custody"
    for (tag,names,_,arm) in arms do
      let some (_,fields) := variants.find? (·.1 == tag.text)
        | problem c tag.toSite "unknown scalar match alternative" "S_MATCH"
      unless names.size == fields.size do problem c tag.toSite "scalar match payload arity differs" "S_MATCH"
      let mut locals := ls
      for name in names, field in fields do
        if name.text != "_" then
          unless checked.bindings[name.toSite.key]? == some field do
            problem c name.toSite "scalar match payload metadata differs" "S_UNSUPPORTED"
          -- Payload scope shadows even a same-spelled consumed outer owner.
          locals := locals.insert name.text ⟨name,field⟩
      unless sameState entry (← eval c locals entry arm) do
        problem c arm.site "scalar match arm changes owner custody"
    return entry
  | .field (.name token) field =>
    if let some binding := ls[token.text]? then
      if c.model.types.residents.contains binding.type.spelling then
        let some loan := c.activeResident | problem c field.toSite "resident projection is outside its lexical arm"
        unless field.text == "value" && loan.binder == binding.token.toSite.key &&
            loan.role == binding.type.spelling && live.any (fun d => d.identity == .inl loan.parent) do
          problem c field.toSite "resident projection requires its exact live parent and binding"
        return live
    eval c ls live (.name token)
  | .unary _ a | .field a _ | .awaitTask _ a => eval c ls live a
  | .index a _ b => eval c ls (← eval c ls live a) b
  | .window a _ b z => eval c ls (← eval c ls (← eval c ls live a) b) z
  | .binary t a b =>
    let before ← eval c ls live a
    let after ← eval c ls before b
    if ["&&","||"].contains t.text && !sameState before after then
      problem c t.toSite "short-circuit paths disagree about owner custody"
    if ["+","-","*"].contains t.text && before.any (fun d => !d.retained && c.model.pending d.ty) then
      problem c t.toSite "a modeled trap cannot abandon a pending duty; consume it before this operation"
    return after
  | .propagate t a =>
    if c.activeResident.isSome then
      problem c t.toSite "propagation cannot exit an active lexical resident arm"
    let after <- eval c ls live a
    propagateExit c t.toSite after
    return after
  | .call t args =>
    if c.model.types.residentProducers.contains t.text && c.residentAcquire != some t.toSite.key then
      problem c t.toSite "a resident producer requires a direct lexical match"
    let signature := c.model.types.signatures[t.text]?
    if c.activeResident.isSome then
      if let some sig := signature then
        for (((_,ty),mode),arg) in (sig.params.zip sig.modes).zip args do
          if c.model.linear ty then
            if let .name name := arg then
              if let some binding := ls[name.text]? then
                if c.activeResident.any (fun loan => loan.parent == binding.token.toSite.key) && mode != .view then
                  problem c arg.site "the parent cannot be edited or taken while its resident is live"
            problem c arg.site "resource calls require closing the lexical resident first"
        modify fun p => {p with residentRoots := p.residentRoots.insert t.text}
      if c.model.products.contains t.text then
        problem c t.toSite "a resident arm cannot construct an owning value"
    let mut after := live
    let mut operands : Array (Option OperandTemp) := #[]
    for (a,i) in args.zipIdx do
      after ← eval (withIterationAcquire c none) ls after a
      let temporary : Option OperandTemp := do
        let sig ← signature
        let (_,formal) ← sig.params[i]?
        let mode ← sig.modes[i]?
        operandTemp? c t i formal mode a
      if let some temp := temporary then
        if c.loops.isSome then
          problem c a.site "owner acquisition or construction inside a loop requires a separate profile"
        if after.length ≥ c.ownerLimit then
          problem c a.site s!"at most {c.ownerLimit} simultaneous Source owners are admitted"
        after := {source := a.site.token temp.producer, ty := temp.ty, operand := some temp.identity} :: after
      operands := operands.push temporary
    if let some sig := signature then
      let permitted := permitsIterationAcquire c.iterationAcquire c.directAcquires t sig after
      if c.loops.isSome && c.acquires.contains t.text && !permitted then
        problem c t.toSite "acquisition inside an active loop requires a separate profile"
      if !after.isEmpty && c.authored.contains t.text && c.acquires.contains t.text then
        problem c t.toSite "a helper acquiring another owner requires a nested-owner profile"
      if after.any (fun d => !d.retained && c.model.pending d.ty) && !c.terminals.contains t.text then
        problem c t.toSite "only the checked terminal may be called while this duty is pending"
      if c.retainedPairs.contains t.text then checkRetainedPair c ls after sig.params args t
      let helperWithLive := c.authored.contains t.text && !after.isEmpty
      for param in sig.params, mode in sig.modes, arg in args, temporary in operands do
        if c.model.linear param.2 then
          if c.model.types.isResource param.2 && mode != .view then
            if let .name actual := arg then
              if let some binding := ls[actual.text]? then
                if c.fn.params.any (fun p => p.mode == .view &&
                    p.name.toSite.key == binding.token.toSite.key) then
                  problem c arg.site "a view resource cannot be passed for edit or take"
          if mode == .take then
            if let some temp := temporary then
              after ← takeDuty c arg.site after (.inr temp.identity)
            else after ← takeNamed c ls after arg
          else if mode != .edit && mode != .view then
            problem c arg.site "owner inputs require an explicit edit or take mode"
      if c.produces.contains t.text && !c.model.types.residentProducers.contains t.text then
        remember c t.toSite after sig.result helperWithLive
      if operands.any Option.isSome then
        modify fun p => {p with operands := p.operands.insert t.toSite.key operands}
    else if c.model.types.domains.contains t.text && live.any (fun d => !d.retained && c.model.pending d.ty) then
      problem c t.toSite "a modeled trap cannot abandon a pending duty; consume it before this operation"
    else if c.model.products.contains t.text then
      if let some a := args[0]? then after ← takeNamed c ls after a
    return after
  | .spawn t _ =>
    unless live.isEmpty do problem c t.toSite "scalar task scope cannot retain a live owner"
    return live
  | _ => return live

private def join (c : Walk) (s : Site) (flows : Array (Option (List Duty))) : Check (Option (List Duty)) := do
  let continuing := flows.filterMap id
  let some first := continuing[0]? | return none
  unless continuing.all (sameState first) do problem c s "continuing branches disagree about owner custody"
  return some first

private def declared (c : Walk) (name : Token) (fallback : Ty) := (c.checked.bind
    fun cf => cf.bindings[name.toSite.key]?).getD fallback

private def extend (c : Walk) (ls : Locals) (live : List Duty) (n : Token) (fallback : Ty)
    (policy : Option FailurePolicy := none) : Locals × List Duty := Id.run do
  let ty := declared c n fallback
  if n.text == "_" then return (ls,live)
  let vars := ls.insert n.text ⟨n,ty⟩
  return (vars, if c.model.linear ty then {source := n, ty, policy} :: live else live)

private def applyBinding (c : Walk) (ls : Locals) (live : List Duty) (n : Token) (e : Expr)
    (annotation : Option Token := none) : Check (Locals × List Duty) := do
  let inferred := exprTy c ls e
  let ty := declared c n ((annotation.map fun t => c.model.types.asType t.text).getD inferred)
  let mut after ← eval c ls live e
  if c.model.linear ty then
    if c.loops.isSome then problem c n.toSite "owner acquisition or construction inside a loop requires a separate profile"
    if let .name _ := e then
      if c.model.types.isResource ty then problem c n.toSite "owners cannot be copied or aliased"
      after ← takeNamed c ls after e
  return extend c ls after n ty

private def failReturn (c : Walk) (s : Site) (e : Expr) (live : List Duty) : Check Unit := do
  if sameState live c.expected then return
  if let .call t _ := e then
    if (t.text.splitOn ".").getLastD t.text == "Err" && c.expected.isEmpty && live.all (fun d => d.policy.isSome) then
      modify fun p => {p with failures := p.failures.insert s.key ⟨cleanupOrder live⟩}
      return
  problem c s "ordinary return must consume the live owner and retain exactly the borrowed inputs"

private def returned (c : Walk) (ls : Locals) (s : Site) (e : Expr) (live : List Duty) : Check Unit := do
  let mut flow ← eval c ls live e
  if c.model.linear c.result then
    match e with
    | .name _ => flow ← takeNamed c ls flow e
    | .call t as =>
      if let .result good bad := c.result then
        let payload := if t.text == "Ok" then some good else if t.text == "Err" then some bad else none
        if let some ty := payload then
          if c.model.linear ty then
            let some a := as[0]? | problem c s "owning alternative requires its named payload"
            flow ← takeNamed c ls flow a
    | _ => problem c s "owning return requires a named value or a complete constructor"
  if let some loan := c.activeResident then
    let denied := "the first resident arm must fall through without loops, transfers or owning scopes"
    let [parent] := flow | problem c s denied
    let some checked := c.checked | problem c s denied
    unless parent.identity == .inl loan.parent && parent.retained &&
        parent.operand.isNone && parent.policy.isNone &&
        c.model.types.isResource parent.ty && !c.model.pending parent.ty &&
        (c.model.types.resources[parent.ty.spelling]?).any Option.isSome &&
        c.fn.params.any (fun formal => formal.mode == .view && formal.type.isSome &&
          formal.name.toSite.key == loan.parent) &&
        sameState flow c.expected && residentReturnShape c.model.types c.result &&
        (checked.exprs[e.site.key]?).any (fun info => info.type == c.result) do
      problem c s denied
    let returnSite := ResidentReturnSite.mk loan c.result
    modify fun p => {p with residentReturns := p.residentReturns.insert s.key returnSite}
  failReturn c s e flow

private partial def block (c : Walk) (ls : Locals) (live : List Duty) (stmts : Array Stmt) :
    Check (Option (List Duty)) := do
  let mut locals := ls
  let mut flow := live
  for st in stmts do
    let s := st.site
    modify fun p => {p with entries := p.entries.insert s.key flow}
    if c.activeResident.isSome then
      match st with
      | .ret _ none | .transfer .. | .loop .. | .count .. | .usingOwner .. | .taskScope .. | .patternBind .. =>
        problem c s "the first resident arm must fall through without loops, transfers or owning scopes"
      | _ => pure ()
    match st with
    | .ret _ none =>
      unless sameState flow c.expected do problem c s "return leaves outstanding owner duties"
      return none
    | .ret _ (some e) => returned c locals s e flow; return none
    | .bind n annotation e =>
      let (ls',next) ← applyBinding c locals flow n e annotation
      locals := ls'; flow := next
    | .assign n e =>
      if let some dest := locals[n.text]? then
        if c.model.linear dest.type then problem c n.toSite "an owner cannot be replaced by assignment"
      flow ← eval c locals flow e
    | .assignField n _ e =>
      if let some dest := locals[n.text]? then
        if c.model.linear dest.type then problem c n.toSite "owned product fields cannot be assigned"
      flow ← eval c locals flow e
    | .usingOwner p n e =>
      let policy ← match p.text with
        | "keep" => pure FailurePolicy.keep | "replace" => pure FailurePolicy.replace
        | _ => problem c p.toSite "failure scope requires an explicit keep or replace policy" "S_SCOPE"
      let .result ownerType errorType := exprTy c locals e
        | problem c n.toSite "failure scope requires a direct owner acquisition" "S_SCOPE"
      unless c.model.types.isResource ownerType && !c.model.pending ownerType do
        problem c n.toSite "failure scope requires a synchronous owner acquisition" "S_SCOPE"
      let .result _ enclosingError := c.result | problem c s "failure scopes require a scalar Result return contract" "S_SCOPE"
      unless errorType == enclosingError do problem c s "acquisition and enclosing error contracts must match exactly" "S_SCOPE"
      if c.loops.isSome then problem c s "acquisition inside an active loop requires a separate profile"
      if flow.length ≥ c.ownerLimit then problem c s s!"at most {c.ownerLimit} simultaneous Source owners are admitted"
      if !c.expected.isEmpty then problem c s "failure scopes require no incoming owners" "S_SCOPE"
      if let .named resource := ownerType then
        if let some (some finalizer) := c.model.types.resources[resource]? then
          if let some signature := c.model.types.signatures[finalizer]? then
            if let .result _ cleanupError := signature.result then
              unless cleanupError == enclosingError do
                problem c s "finalizer and enclosing error contracts must match exactly" "S_SCOPE"
      let after ← eval c locals flow e
      propagateExit c s after
      let (ls',next) := extend c locals after n ownerType (some policy)
      locals := ls'; flow := next
    | .branch cond yes no =>
      let entry ← eval c locals flow cond
      let merged ← join c s #[← block c locals entry yes, ← block c locals entry no]
      let some next := merged | return none
      flow := next
    | .loop cond body | .count _ cond body =>
      -- Count endpoints retain their original once-only context. While tests
      -- remain active-loop evaluations; neither receives a match capability.
      let header := loopHeaderWalk c flow (st matches .loop ..)
      let entry ← eval header locals flow cond
      unless sameState flow entry do problem c s "loop header must preserve entry owner custody"
      -- No new nested-loop acquisition profile: an enclosing loop keeps this
      -- permission off, even when its current duty tuple happens to be empty.
      let after <- block (loopBodyWalk c flow (st matches .count ..)) locals flow body
      if let some back := after then
        unless sameState back flow do problem c s "loop back edge must preserve entry owner custody"
    | .transfer _ =>
      if let some entry := c.loops then
        unless sameState flow entry do problem c s "loop control must preserve entry owner custody"
      return none
    | .unpack _ names e =>
      if c.loops.isSome then problem c s "wrapper unpack inside loops requires a separate profile"
      let ty := exprTy c locals e
      if c.model.linear ty then
        flow ← takeNamed c locals flow e
      for name in names, f in c.model.fields ty do
        if name.text == "_" && c.model.linear f.2 then problem c name.toSite "an owning field cannot be discarded"
        let (ls',next) := extend c locals flow name f.2
        locals := ls'; flow := next
    | .patternBind tag names v bad =>
      let ty := exprTy c locals v
      let entry ← eval c locals flow v
      let exit ← block c locals entry bad
      if exit.isSome then problem c tag.toSite "a failed pattern must leave its enclosing block" "S_MATCH"
      let payload := ((c.model.types.alternatives ty).find? fun arm => arm.1 == tag.text).map (·.2) |>.getD #[]
      flow := entry
      for n in names, p in payload do
        let (ls',next) := extend c locals flow n p
        locals := ls'; flow := next
    | .matchValue _ e arms =>
      if let .call target args := e then
        if let some role := c.model.types.residentProducers[target.text]? then
          if c.activeResident.isSome || (c.loops.isSome && !c.iterationBody) then
            problem c s "resident matches require one non-loop lexical arm"
          let registered := c.model.types.residents[role]!
          let some checked := c.checked | problem c s "resident match requires checked Source metadata"
          let some call := checked.exprs[e.site.key]? | problem c s "resident call metadata is absent"
          let some sig := c.model.types.signatures[target.text]? | problem c s "resident signature is absent"
          unless call.call == some (.procedure target.text) && call.type == sig.result &&
              args.size == sig.params.size do problem c s "resident producer metadata differs"
          let some (.name root) := args[registered.parentInput]? | problem c s "resident parent must name its exact duty"
          let some binding := locals[root.text]? | problem c root.toSite "resident parent is unavailable"
          let identity : DutyId := .inl binding.token.toSite.key
          let [parent] := flow | problem c s "resident match requires one ordinary parent duty"
          unless parent.identity == identity && parent.ty == registered.parent && parent.operand.isNone &&
              parent.policy.isNone && c.model.types.isResource parent.ty && !c.model.pending parent.ty &&
              (checked.origins[root.toSite.key]?).any (fun t => t.toSite.key == binding.token.toSite.key) do
            problem c root.toSite "resident match requires its exact ordinary finalized parent"
          if let some loopEntry := c.loops then
            unless parent.retained && sameState flow loopEntry && c.fn.params.any (fun formal =>
                formal.mode == .view && formal.type.isSome &&
                formal.name.toSite.key == parent.source.toSite.key) do
              problem c s "loop residents require the exact explicit retained view formal"
          unless checked.effects.isEmpty && checked.params.all (fun (_,ty) =>
              c.model.types.isScalar ty || ty == registered.parent) do
            problem c s "resident callers require scalar inputs and their one ordinary parent"
          let entry <- eval {c with residentAcquire := some e.site.key} locals flow e
          unless sameState entry flow do problem c s "resident acquisition changes Source parent custody"
          let mut alternatives := #[]
          for (tag,names,body) in arms do
            if tag.text == "Ok" then
              let #[name] := names | problem c tag.toSite "resident success requires one named payload"
              if name.text == "_" then problem c name.toSite "resident success requires a lexical binding"
              unless checked.bindings[name.toSite.key]? == some (.named role) do
                problem c name.toSite "resident binding type metadata differs"
              let fact : ResidentSite := {producer := target.text,role := role,parent := binding.token.toSite.key,binder := name.toSite.key}
              modify fun p => {p with residents := p.residents.insert e.site.key fact}
              let armLocals := locals.insert name.text {token := name,type := .named role}
              let exit <- block {c with activeResident := some fact,residentAcquire := none} armLocals entry body
              unless exit.isNone || exit.any (sameState entry) do
                problem c tag.toSite "resident success must preserve its parent and fall through"
              alternatives := alternatives.push exit
            else
              let .result _ err := sig.result | problem c s "resident result must be a Result"
              let mut armLocals := locals
              for name in names do armLocals := armLocals.insert name.text {token := name,type := err}
              alternatives := alternatives.push (<- block c armLocals entry body)
          let some next <- join c s alternatives | return none
          flow := next
          continue
      let ty := exprTy c locals e
      let acquisition := iterationMatchAcquire? c flow e
      let transition := iterationMatchTransition? c locals flow e
      let mut entry ← eval (withIterationAcquire c acquisition) locals flow e
      if c.model.linear ty then
        if c.loops.isSome && acquisition.isNone && transition.isNone then
          problem c s "acquisition inside a loop requires a separate profile"
        if let .name _ := e then entry ← takeNamed c locals entry e
        else if entry.length ≥ c.ownerLimit then problem c e.site s!"at most {c.ownerLimit} simultaneous Source owners are admitted"
      let mut alternatives := #[]
      for (tag,ns,body) in arms do
        let payload := ((c.model.types.alternatives ty).find? fun arm => arm.1 == tag.text).map (·.2) |>.getD #[]
        let mut armLocals := locals
        let mut armLive := entry
        for n in ns, p in payload do
          if n.text == "_" && c.model.linear p then problem c n.toSite "an owning payload cannot be discarded"
          let (ls',next) := extend c armLocals armLive n p
          armLocals := ls'; armLive := next
        let exit ← block (withIterationAcquire c none) armLocals armLive body
        if let some remaining := exit then
          if remaining.any (fun duty => ns.any fun n => duty.identity == .inl n.toSite.key) then
            problem c tag.toSite "owner must be consumed before leaving its acquisition arm"
        alternatives := alternatives.push exit
      let some next ← join c s alternatives | return none
      flow := next
    | .capture _ e => flow ← eval c locals flow e
    | .store _ i e => flow ← eval c locals (← eval c locals flow i) e
    | .taskScope _ body =>
      unless flow.isEmpty do problem c s "scalar task scope cannot retain a live owner"
      let some next ← block c locals flow body | return none
      flow := next
  return some flow

private def analyzeFunction (c : Walk) (sig : FunctionType) (statements : Array Stmt) : Except String FunctionPlan := do
  let mut ls := {}
  let mut initial := []
  for p in c.fn.params, named in sig.params do
    let ty := named.2
    ls := ls.insert p.name.text ⟨p.name,ty⟩
    if c.model.linear ty then
      initial := {source := p.name, ty, retained := p.mode != .take} :: initial
  let c := expectedWalk c (initial.filter (·.retained))
  let (endState,plan) ← (block c ls initial statements).run {}
  if let some flow := endState then
    unless sameState flow c.expected do
      failAt c.path ((c.fn.params[0]?.map (·.name.toSite)).getD default)
        "S_RESOURCE" "function exit leaves outstanding owner duties"
  return plan

/-- The typing table and two reverse-call closures are shared by all lexical
    modules. A module walk consumes only its declarations and selected functions. -/
structure Context where
  model : Model
  byName : Std.HashMap String CheckedFunction
  authored : Std.HashSet String
  scalarMatchSites : Std.HashMap String (Std.HashSet (Nat × Nat)) := {}
  failureScopes : Profiles.FailureScopes.Profile := {}
  acquires : Std.HashSet String
  produces : Std.HashSet String
  terminals : Std.HashSet String
  retainedPairs : Std.HashSet String := {}
  retainedForwards : Std.HashMap String Signatures.RetainedPairForward := {}
  directAcquires : Std.HashSet String := {}
  storedTransitions : Std.HashSet String := {}
  phasePermission : Iteration.Permission := {}
  iterationFamily : Option String := none
  deriving Inhabited

/-- Independent boundary computation avoids inlining its Option continuation
    into the complete module/callgraph preparation worker. -/
@[noinline] private def standaloneIterationFamily (units : Array (String × ParsedModule))
    (types : TypeEnv) : Option String := do
  let #[(_,unit)] := units | none
  guard (unit.imports.isEmpty && types.resources.size == 1)
  let #[resource] := unit.declarations.filter (·.value matches .resource _) | none
  guard (!resource.isPublic)
  let .resource (some _) := resource.value | none
  return resource.name.text

def prepare (units : Array (String × ParsedModule)) (types : TypeEnv)
    (typed : Array CheckedFunction) (storedProviders : Std.HashSet String := {})
    (phasePermission : Iteration.Permission := {}) : Context := Id.run do
  let model := Model.infer types
  let mut byName : Std.HashMap String CheckedFunction := {}
  for f in typed do byName := byName.insert f.decl.name.text f
  let mut incoming : Std.HashMap String (Array String) := {}
  let mut direct : Std.HashSet String := {}
  let mut directAcquires : Std.HashSet String := {}
  let mut storedTransitions : Std.HashSet String := {}
  let mut producing : Std.HashSet String := {}
  let mut authored : Std.HashSet String := {}
  let mut terminals : Std.HashSet String := {}
  let pairCalls := Signatures.retainedPairCalls types typed
  let mut retainedPairs := pairCalls.names
  for (_,m) in units do
    for d in m.declarations do
      let .function fd := d.value | continue
      let some sig := types.signatures[d.name.text]? | continue
      if Signatures.retainedPairHeader types d fd sig then retainedPairs := retainedPairs.insert d.name.text
      if !d.isPublic && storedProviders.contains d.name.text &&
          (fd.body matches .provider .. | .signature) &&
          m.declarations.any (fun outcome => !outcome.isPublic &&
            outcome.name.text == sig.result.spelling && (outcome.value matches .sum ..)) then
        storedTransitions := storedTransitions.insert d.name.text
      if fd.body matches .statements .. then authored := authored.insert d.name.text
      else
        if let .result ok _ := sig.result then
          if types.isResource ok && !sig.params.any (fun p => model.linear p.2) then
            direct := direct.insert d.name.text
            -- Keep exact external acquisition seeds separate from the closure.
            -- Framed/operation/authored helpers gain no new loop permission.
            if fd.body matches .provider .. | .signature then
              directAcquires := directAcquires.insert d.name.text
        if sig.params.zip sig.modes |>.any (fun ((_,t),mode) => mode == .take && model.pending t) then terminals := terminals.insert d.name.text
      if model.linear sig.result then producing := producing.insert d.name.text
      if let some inspected := byName[d.name.text]? then
        for called in inspected.calls do incoming := incoming.insert called ((incoming.getD called #[]).push d.name.text)
  let iterationFamily := standaloneIterationFamily units types
  return {
    model, byName, authored
    acquires := closure incoming direct
    produces := closure incoming producing
    terminals, retainedPairs, retainedForwards := pairCalls.forwards
    directAcquires, storedTransitions, iterationFamily, phasePermission
  }

private def functionWalk (ctx : Context) (path name : String) (fn : FunctionDecl)
    (result : Ty) (ownerLimit : Nat) (singleOwner : Std.HashSet String)
    (countOwnerLimit : Option Nat) : Walk := {
  path, model := ctx.model, fn, result
  -- This optional route cap only narrows the explicit ordinary owner limit.
  ownerLimit := match fn.body with
    | .statements body => if (Profiles.countSite? body).isSome then
        min ownerLimit (countOwnerLimit.getD ownerLimit) else ownerLimit
    | _ => ownerLimit
  checked := ctx.byName[name]?
  scalarMatchSites := ctx.scalarMatchSites.getD name {}
  -- Trusted route metadata; exact function/site/type/duty checks remain below.
  compoundScopes := ctx.failureScopes.marked &&
    !ctx.failureScopes.usesCount && !ctx.failureScopes.loopScope
  compoundCountScopes := ctx.failureScopes.marked && ctx.failureScopes.usesCount &&
    ctx.failureScopes.loopScope && !ctx.failureScopes.moduleScope
  selected := singleOwner.contains name
  authored := ctx.authored
  acquires := ctx.acquires
  produces := ctx.produces
  terminals := ctx.terminals
  retainedPairs := ctx.retainedPairs
  retainedForward := ctx.retainedForwards[name]?
  directAcquires := ctx.directAcquires
  storedTransitions := ctx.storedTransitions
  phasePermission := ctx.phasePermission
  iterationFamily := ctx.iterationFamily
}

private structure MatchProof where
  roots : Std.HashSet String := {}
  sites : Std.HashSet (Nat × Nat) := {}

private abbrev MatchCheck := StateT MatchProof (Except String)

private def pureMatchValueType (types : TypeEnv) (ty : Ty) : Bool :=
  Elaboration.Templates.scalarOrResult types ty || copyableRecordShape types ty ||
    copyableOutcomeShape types ty

/-- Private caller headers retain scalar Results; record-payload Results remain
    outside this profile even though existing local-value transport supports them. -/
private def privateMatchCallerType (types : TypeEnv) (ty : Ty) : Bool :=
  Elaboration.Templates.scalarOrResult types ty || copyableRecordShape types ty ||
    (match ty with | .named _ => copyableOutcomeShape types ty | _ => false)

/-- Every actual subtree node carries its checked type and call resolution.
    Resource operations elsewhere in the caller are deliberately not roots. -/
private partial def pureScalarExpression (types : TypeEnv) (checked : CheckedFunction)
    (e : Expr) : MatchCheck Unit := do
  let bad : String → MatchCheck Unit := fun message =>
    liftM <| failAt checked.path e.site "S_UNSUPPORTED" message
  let some info := checked.exprs[e.site.key]?
    | bad "scalar match expression requires checked metadata for every node"
  unless pureMatchValueType types info.type do
    bad "pure match expression cannot reference owners or unsupported value contracts"
  match e with
  | .literal .. | .boolean .. | .name _ => pure ()
  | .unary _ a => pureScalarExpression types checked a
  | .binary _ a b =>
    pureScalarExpression types checked a
    pureScalarExpression types checked b
  | .call _ args =>
    match info.call with
    | some (.procedure name) => modify fun p => {p with roots := p.roots.insert name}
    | some (.convert _) | some .lanes | some (.alternative ..) => pure ()
    | some (.record ty) =>
      unless copyableRecordShape types ty do bad "pure match constructors require a closed copyable record"
    | _ => bad "scalar match calls require an exact checked scalar conversion, Result constructor or pure Source procedure"
    for a in args do pureScalarExpression types checked a
  | .field base _ =>
    -- Checking the base prevents a scalar projection from hiding an owned product.
    pureScalarExpression types checked base
  | .matchValue t value arms =>
    pureScalarExpression types checked value
    for (_,_,_,arm) in arms do pureScalarExpression types checked arm
    modify fun p => {p with sites := p.sites.insert t.toSite.key}
  | _ => bad "scalar match expressions exclude propagation, views, host paths and task operations"

/-- Exact function/site authority is derived internally. Pure helpers with no
    duties retain admission; a caller can own resources outside the subtree. -/
private def certifyScalarMatchSites (types : TypeEnv) (typed : Array CheckedFunction) :
    Except String (Std.HashMap String (Std.HashSet (Nat × Nat))) := do
  let mut certified : Std.HashMap String (Std.HashSet (Nat × Nat)) := {}
  if types.resources.isEmpty then return certified
  let mut roots : Std.HashSet String := {}
  for checked in typed do
    let .function fn := checked.decl.value | continue
    let .statements body := fn.body | continue
    let expressions := Profiles.scalarMatchValues body
    if expressions.isEmpty then continue
    let scalarHeader := Elaboration.Templates.scalarOrResult types checked.result &&
      checked.params.all (fun p => Elaboration.Templates.scalarOrResult types p.2)
    let privateHeader := !checked.decl.isPublic && privateMatchCallerType types checked.result &&
      checked.params.all (fun p => privateMatchCallerType types p.2)
    unless (scalarHeader || privateHeader) && fn.params.all (fun p => p.mode == .value) do
      failAt checked.path expressions[0]!.site "S_UNSUPPORTED" "scalar match callers require value-only scalar or scalar-payload Result contracts"
    -- New private callers themselves must satisfy the existing whole-body pure
    -- closure. Old scalar callers may still own resources outside their subtree.
    unless scalarHeader do roots := roots.insert checked.decl.name.text
    let run : MatchCheck Unit := do
      for e in expressions do
        unless (← get).sites.contains e.site.key do pureScalarExpression types checked e
    let (_,proof) ← run.run {roots}
    roots := proof.roots
    certified := certified.insert checked.decl.name.text proof.sites
  Elaboration.Templates.checkPure types typed roots "scalar match expression callees"
    (some (pureMatchValueType types))
    (some (pureMatchValueType types))
  return certified

private def checkModule (ctx : Context) (path : String) (m : ParsedModule) (ownerLimit : Nat)
    (singleOwner : Std.HashSet String) (countOwnerLimit : Option Nat) : Except String Plan := do
  let model := ctx.model
  let types := model.types
  let mut funcs := {}
  for d in m.declarations do
    let t := Ty.named d.name.text
    if model.products.contains d.name.text then
      if d.isPublic then failAt path d.name.toSite "S_VISIBILITY" "owned products require private visibility"
      let fields := types.fields t
      unless fields.size ≤ 5 && (fields[0]?.any fun f => types.isResource f.2) &&
          fields.all (fun f => !model.linear f.2 || f.1 == fields[0]!.1) do
        failAt path d.name.toSite "S_UNSUPPORTED" "owned products require one first owner and bounded copyable metadata"
      if model.pending fields[0]!.2 then
        failAt path d.name.toSite "S_UNSUPPORTED" "owned product requires a standalone ordinary private resource"
      let attrs := fields.extract 1 fields.size
      unless attrs.all (fun f => types.isScalar f.2 || types.isRecord f.2) &&
          attrs.foldl (fun n f => n + types.width f.2) 0 ≤ 4 do
        failAt path d.name.toSite "S_UNSUPPORTED" "owned metadata requires at most four words of copyable scalar or record fields"
    else if (types.fields t).any (fun f => model.linear f.2) then
      failAt path d.name.toSite "S_UNSUPPORTED" "owned products cannot be nested in records"
  checkOutcomes path m types
  for d in m.declarations do
    let t := Ty.named d.name.text
    if let .resource (some close) := d.value then
      unless (types.signatures[close.text]?).any (fun sig =>
        sig.params.size == 1 && sig.params[0]?.any (fun p => p.2 == t) && sig.modes[0]? == some .take &&
          (sig.result matches .result ..)) do
        failAt path close.toSite "S_RESOURCE" "resource finalizer must consume exactly this resource on both exits"
      if let some sig := types.signatures[close.text]? then
        if model.linear sig.result then
          failAt path close.toSite "S_RESOURCE"
            "resource finalizer must consume its owner without returning an owned value on either exit"
  if types.resources.isEmpty then return ⟨model,funcs⟩
  for d in m.declarations do
    if let .function fn := d.value then
      if let .statements stmts := fn.body then
        if let some sig := types.signatures[d.name.text]? then
          let walk := functionWalk ctx path d.name.text fn sig.result ownerLimit singleOwner countOwnerLimit
          let plan ← analyzeFunction walk sig stmts
          funcs := funcs.insert d.name.text plan
  -- Closed numeric instances are checked functions outside the authored module
  -- declaration array. Their certified match bodies still need the duty walk.
  for (name,checked) in ctx.byName do
    unless checked.path == path && ctx.scalarMatchSites.contains name && !funcs.contains name do continue
    let .function fn := checked.decl.value | continue
    let .statements stmts := fn.body | continue
    let some sig := types.signatures[name]?
      | failAt path checked.decl.name.toSite "S_UNSUPPORTED" "checked scalar helper signature is missing"
    let walk := functionWalk ctx path name fn sig.result ownerLimit singleOwner countOwnerLimit
    funcs := funcs.insert name (← analyzeFunction walk sig stmts)
  return ⟨model,funcs⟩

/-- First complete ordinary custody for the entire graph. A later unrelated loss
    must take precedence over a restrictive profile violation in an earlier unit. -/
def checkUnits (units : Array (String × ParsedModule)) (types : TypeEnv) (typed : Array CheckedFunction)
    (ownerLimit := 4) (singleOwner : Std.HashSet String := {})
    (storedProviders : Std.HashSet String := {})
    (phasePermission : Iteration.Permission := {})
    (failureScopes : Profiles.FailureScopes.Profile := {})
    (countOwnerLimit : Option Nat := none) : Except String (Array Plan) := do
  let ctx := prepare units types typed storedProviders phasePermission
  let certified ← certifyScalarMatchSites types typed
  let ctx := {ctx with scalarMatchSites := certified, failureScopes}
  let plans ← units.mapM fun (path,m) => checkModule ctx path m ownerLimit singleOwner countOwnerLimit
  if singleOwner.isEmpty then return plans
  let mut found : Std.HashSet String := {}
  for (path,m) in units, plan in plans do
    for d in m.declarations do
      if !singleOwner.contains d.name.text then continue
      let some f := plan.functions[d.name.text]? | continue
      found := found.insert d.name.text
      if let some s := f.profileViolation then
        failAt path s "S_SCOPE" "normal opaque imports require at most one live Source owner and no live-owner producer helper"
  if let some unknown := singleOwner.toList.find? (!found.contains ·) then
    throw s!"single_owner_functions names an unknown checked function '{unknown}'"
  return plans

def check (path : String) (m : ParsedModule) (types : TypeEnv) (typed : Array CheckedFunction := #[])
    (ownerLimit := 4) (singleOwner : Std.HashSet String := {}) : Except String Plan := do
  return (← checkUnits #[(path,m)] types typed ownerLimit singleOwner)[0]!

def analyze (path : String) (m : ParsedModule) : Except String Plan :=
  check path m (declarationTypes m)

end Vive.Surface.Ownership
