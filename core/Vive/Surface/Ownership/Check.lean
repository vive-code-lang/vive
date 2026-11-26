-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Surface.Ownership.Signatures
import Vive.Surface.Ownership.RefusalEvidence

namespace Vive.Surface.Ownership

private structure Walk where
  path : String
  model : Model
  fn : FunctionDecl
  result : Ty
  checked : Option CheckedFunction := none
  expected : List Duty := []
  loops : Option (List Duty) := none
  selected : Bool := false
  authored : Std.HashSet String := {}
  produces : Std.HashSet String := {}
  terminals : Std.HashSet String := {}
  residentAcquire : Option (Prod Nat Nat) := none
  diagnosticProviders : Option (Std.HashMap String Provider.CallPlan) := none
  refusal : Option RefusalSite := none
  residents : List ResidentSite := []
  enclosingOwners : List Duty := []
  /-- The one certified iterator argument that may flow through an operation
      call without the ordinary resident-name rejection. -/
  residentExempt : Option (Nat × Nat) := none
  deriving Inhabited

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

private def takeDuty (c : Walk) (s : Site) (live : List Duty) (identity : DutyId)
    (target : Option (Token × String × String) := none) : Check (List Duty) := do
  let some atName := live.find? (fun d => d.identity == identity)
    | problem c s "owner is unavailable or already consumed"
  if c.enclosingOwners.any (·.identity == identity) then
    problem c s "close the lexical resident before transferring an enclosing owner"
  if atName.retained then problem c s "a retained input cannot be consumed"
  let some top := live.find? (!·.retained)
    | problem c s "owner is unavailable or already consumed"
  if top.identity != identity then
    let message := "consume the innermost live owner first"
    let details := do
      let refusal ← c.refusal
      let (invocation,callee,formal) ← target
      let checked ← c.checked
      let binding ← checked.origins[s.key]?
      guard (atName.identity == .inl binding.toSite.key)
      let plan ← c.diagnosticProviders.bind (·[callee]?)
      guard (c.model.finalizers[atName.ty.spelling]? == some callee)
      RefusalEvidence.explain c.path checked.decl.name.text refusal s invocation formal plan c.model live atName top
    if let some d := details then
      liftM <| (failAt c.path s "S_RESOURCE" message : Except String Unit).mapError (Operations.Diagnostics.withDetails · d)
    else problem c s message
  return live.filter (fun d => d.identity != atName.identity)

private def takeNamed (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : Check (List Duty) := do
  let .name t := e | problem c e.site "move requires a named owner"
  let some v := ls[t.text]? | problem c t.toSite "owner is unavailable or already consumed"
  takeDuty c t.toSite live (.inl v.token.toSite.key)

/-- All arguments are evaluated before the call. Recheck the resolved
    duty at that point: a later argument may have already consumed it. -/
private def ownerActual (c : Walk) (ls : Locals) (live : List Duty)
    (actual : Expr) (temp : Option OperandTemp) (mode : ParamMode) : Check DutyId := do
  if let some operand := temp then return .inr operand.identity
  let .name name := actual | problem c actual.site "an owner argument must name its binding"
  let some binding := ls[name.text]? | problem c actual.site "owner is unavailable or already consumed"
  let id : DutyId := .inl binding.token.toSite.key
  let some duty := live.find? (·.identity == id) | problem c actual.site "owner is unavailable or already consumed"
  if duty.retained && mode != .view then
    if c.fn.params.any (fun p => p.mode == .view && p.name.toSite.key == binding.token.toSite.key) then
      problem c actual.site "a view resource cannot be passed for edit or take"
    if mode == .take then problem c actual.site "a retained input cannot be consumed"
  return id

/-- A produced owner remains the caller's duty until every operand is ready. -/
private def operandTemp? (c : Walk) (outer : Token) (index : Nat) (formal : Ty)
    (mode : ParamMode) (arg : Expr) : Option OperandTemp := do
  guard (mode == .take && c.model.linear formal && (arg matches .call .. | .propagate ..))
  let checked ← c.checked
  let info ← checked.exprs[arg.site.key]?
  guard (info.type == formal)
  return {identity := (outer.toSite.key,index), source := arg.site, ty := formal, producer := info.call}

/-- All taking operands transfer together. The caller can remove a prefix
    from its cleanup stack in either formal order. -/
private def transfer (c : Walk) (ls : Locals) (live : List Duty) (types : Array Ty)
    (modes : Array ParamMode) (args : Array Expr) (operands : Array (Option OperandTemp))
    (target : Option (Token × String × String) := none) :
    Check (List Duty) := do
  let mut seen : List DutyId := []
  let mut moved : List (DutyId × Site) := []
  for ty in types, mode in modes, arg in args, temporary in operands do
    unless c.model.linear ty do continue
    let id ← ownerActual c ls live arg temporary mode
    if seen.contains id then problem c arg.site "owner arguments must be distinct"
    seen := id :: seen
    if mode == .take then moved := (id,arg.site) :: moved
    else if mode != .edit && mode != .view then
      problem c arg.site "owner inputs require an explicit view, edit or take mode"
  let mut after := live
  for d in live do
    if let some site := moved.lookup d.identity then
      after ← takeDuty c site after d.identity target
  return after

private def propagateExit (c : Walk) (s : Site) (live : List Duty) : Check Unit := do
  if sameState live c.expected then return
  unless sameState (live.filter (·.retained)) c.expected && live.all (fun d => d.retained || d.policy.isSome) do
    problem c s "propagation can abandon a live owner; finalize explicitly first"
  modify fun p => {p with failures := p.failures.insert s.key ⟨cleanupOrder live⟩}

private def remember (c : Walk) (s : Site) (live : List Duty) (result : Ty) (helper : Bool) : Check Unit := do
  if c.selected && ((live.foldl (fun n d => n + c.model.types.ownerCount d.ty) 0 + c.model.types.ownerCount result > 1) || helper) then
    modify fun p => {p with profileViolation := p.profileViolation <|> some s}

private def closure (incoming : Std.HashMap String (Array String)) (seeds : Std.HashSet String) : Std.HashSet String := Id.run do
  let mut marked := seeds
  let mut pending := seeds.toList
  while !pending.isEmpty do
    let called := pending.head!; pending := pending.tail!
    for caller in incoming.getD called #[] do
      if !marked.contains caller then marked := marked.insert caller; pending := caller :: pending
  return marked

mutual
/-- A registered resident operation consumes its certified iterator through the
    ambient lexical resident site. Both arguments resolve through their checked
    origin certificates, never their spelling. The parent stays an ordinary live
    duty, neither argument transfers custody, and the call records a
    ResidentCallSite for the anchored lowering. -/
private partial def checkResidentOperation (c : Walk) (ls : Locals) (live : List Duty)
    (t : Token) (args : Array Expr) (e : Expr) : Check (Option (List Duty)) := do
  let types := c.model.types
  let some op := types.residentOperations[t.text]? | return none
  let some checked := c.checked
    | problem c t.toSite "resident operation requires checked Source metadata" "S_UNSUPPORTED"
  let some call := checked.exprs[e.site.key]?
    | problem c t.toSite "resident operation call metadata is absent" "S_UNSUPPORTED"
  let some sig := types.signatures[t.text]?
    | problem c t.toSite "resident operation signature is absent"
  unless call.call == some (.procedure t.text) && call.type == sig.result do
    problem c t.toSite "resident operation metadata differs"
  unless args.size == sig.params.size && args.size == 2 do
    problem c t.toSite "resident operations require exactly one parent and one iterator"
  let some parentArg := args[op.parentInput]?
    | problem c t.toSite "resident operation parent argument is missing"
  let some iterArg := args[op.residentInput]?
    | problem c t.toSite "resident operation iterator argument is missing"
  let .name parentName := parentArg
    | problem c parentArg.site "resident operation parent must name its binding"
  let .name iterName := iterArg
    | problem c iterArg.site "resident operation iterator must name its binding"
  let some parentOrigin := checked.origins[parentArg.site.key]?
    | problem c parentArg.site "resident operation parent lacks its origin certificate" "S_UNSUPPORTED"
  let some iterOrigin := checked.origins[iterArg.site.key]?
    | problem c iterArg.site "resident operation iterator lacks its origin certificate" "S_UNSUPPORTED"
  let some parentBinding := ls[parentName.text]?
    | problem c parentArg.site "resident operation parent is unavailable"
  let some iterBinding := ls[iterName.text]?
    | problem c iterArg.site "resident operation iterator is unavailable"
  unless parentBinding.token.toSite.key == parentOrigin.toSite.key do
    problem c parentArg.site "resident operation parent must resolve through its origin"
  unless iterBinding.token.toSite.key == iterOrigin.toSite.key do
    problem c iterArg.site "resident operation iterator must resolve through its origin"
  let some site := c.residents.find? (·.binder == iterOrigin.toSite.key)
    | problem c iterArg.site "resident operation requires an active resident iterator"
  let some registered := types.residents[op.role]?
    | problem c t.toSite "resident operation role is unregistered"
  unless site.role == op.role do
    problem c iterArg.site "resident operation role differs from its iterator"
  unless site.parent == parentOrigin.toSite.key do
    problem c parentArg.site "resident operation parent differs from the iterator's resident"
  unless iterBinding.type.spelling == op.role do
    problem c iterArg.site "resident operation iterator type differs from its role"
  let some parent := live.find? (fun d => d.identity == .inl site.parent)
    | problem c parentArg.site "resident operation parent is unavailable"
  unless parent.ty == registered.parent do
    problem c parentArg.site "resident operation parent type differs from its role"
  -- Membership in the role's registered producers, never a single-producer
  -- spelling assumption: several producers may share one anchored role. The
  -- member is the active resident's issuing acquisition, never the operation
  -- being called.
  unless types.residentProducers[site.producer]? == some op.role do
    problem c t.toSite "resident operation is not a registered producer of its role"
  -- Arguments evaluate in authored order. Only the certified iterator escapes
  -- the ordinary resident-name rejection; its custody stays lexical.
  let mut after := live
  for (a,i) in args.zipIdx do
    after ← eval {c with residentExempt := if i == op.residentInput then some iterArg.site.key else none} ls after a
  if after.any (fun d => !d.retained && c.model.pending d.ty) && !c.terminals.contains t.text then
    problem c t.toSite "only the checked terminal may be called while this duty is pending"
  modify fun p => {p with residentCalls := p.residentCalls.insert e.site.key ⟨t.text,site⟩}
  return some after

private partial def eval (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : Check (List Duty) := do
  match e with
  | .name t =>
    if let some v := ls[t.text]? then
      if c.residentExempt == some t.toSite.key then return live
      if c.model.types.residents.contains v.type.spelling then
        problem c t.toSite "a resident may only be used by its lexical value projection"
      if c.model.linear v.type then
        unless live.any (fun d => d.identity == .inl v.token.toSite.key) do
          problem c t.toSite "owner is unavailable or already consumed"
    return live
  | .matchValue t value arms =>
    let some checked := c.checked
      | problem c t.toSite "resource scalar matches require checked ownership metadata" "S_UNSUPPORTED"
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
      if let some role := c.model.types.residents[binding.type.spelling]? then
        if field.text == "value" && role.kind != .word then
          problem c field.toSite "anchored residents have no value projection"
        let some loan := c.residents.find? (·.binder == binding.token.toSite.key)
          | problem c field.toSite "resident projection is outside its lexical arm"
        unless field.text == "value" && loan.binder == binding.token.toSite.key &&
            loan.role == binding.type.spelling && live.any (fun d => d.identity == .inl loan.parent) do
          problem c field.toSite "resident projection requires its exact live parent and binding"
        return live
      if c.model.linear (exprTy c ls e) then
        problem c field.toSite "unpack the owning record to transfer a field"
    eval c ls live (.name token)
  | .field a field =>
    if c.model.linear (exprTy c ls a) then
      problem c field.toSite "bind an owning record before projecting a field"
    eval c ls live a
  | .unary _ a | .awaitTask _ a => eval c ls live a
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
    let mut after ← eval c ls live a
    if a matches .name _ then
      if c.model.linear (exprTy c ls a) then after ← takeNamed c ls after a
    propagateExit c t.toSite after
    return after
  | .call t args =>
    -- Registered resident operations bind before the ordinary owner-transfer
    -- path; their iterator is not an ordinary value.
    if let some after ← checkResidentOperation c ls live t args e then return after
    if c.model.types.residentProducers.contains t.text && c.residentAcquire != some t.toSite.key then
      problem c t.toSite "a resident producer requires a direct lexical match"
    let resolution := c.checked.bind fun f => f.exprs[e.site.key]?.bind (·.call)
    let signature := match resolution with
      | some (.procedure n) => c.model.types.signatures[n]?
      | none => c.model.types.signatures[t.text]?
      | _ => none
    let payload := match resolution with
      | some (.alternative ty ordinal) => (c.model.types.alternatives ty)[ordinal]!.2
      | some (.record ty) => (c.model.types.fields ty).map (·.2)
      | _ => #[]
    if let some (.alternative ty _) := resolution then
      if c.model.types.ownerTypes.contains ty.spelling then
        problem c t.toSite "only the provider may construct its opaque stored outcome" "S_VISIBILITY"
    if let some sig := signature then
      for mode in sig.modes, arg in args do
        let .name name := arg | continue
        let some binding := ls[name.text]? | continue
        if mode != .view && c.residents.any (fun loan => loan.parent == binding.token.toSite.key) then
          problem c arg.site "the parent cannot be edited or taken while its resident is live"
    let mut after := live
    let formals := signature.map (fun sig => sig.params.map (·.2)) |>.getD payload
    let modes := signature.map (·.modes) |>.getD (Array.replicate payload.size .take)
    let mut operands : Array (Option OperandTemp) := #[]
    for (a,i) in args.zipIdx do
      after ← eval c ls after a
      let temporary : Option OperandTemp := do
        operandTemp? c t i (← formals[i]?) (← modes[i]?) a
      if let some temp := temporary then
        after := {source := a.site.token temp.ty.spelling, ty := temp.ty, operand := some temp.identity} :: after
      operands := operands.push temporary
    if operands.any Option.isSome then
      modify fun p => {p with operands := p.operands.insert t.toSite.key operands}
    if let some sig := signature then
      if after.any (fun d => !d.retained && c.model.pending d.ty) && !c.terminals.contains t.text then
        problem c t.toSite "only the checked terminal may be called while this duty is pending"
      let helperWithLive := c.authored.contains t.text && !after.isEmpty
      let target := do
        let _ ← c.refusal
        let .procedure name ← resolution | none
        let #[(formal,_)] := sig.params | none
        return (t,name,formal)
      after ← transfer c ls after (sig.params.map (·.2)) sig.modes args operands target
      if c.produces.contains t.text && !c.model.types.residentProducers.contains t.text then
        remember c t.toSite after sig.result helperWithLive
    else if c.model.types.domains.contains t.text && live.any (fun d => !d.retained && c.model.pending d.ty) then
      problem c t.toSite "a modeled trap cannot abandon a pending duty; consume it before this operation"
    else if payload.any c.model.linear then
      after ← transfer c ls after payload modes args operands
    else if resolution.isNone && c.model.products.contains t.text then
      if let some a := args[0]? then after ← takeNamed c ls after a
    return after
  | .spawn t _ =>
    unless live.isEmpty do problem c t.toSite "scalar task scope cannot retain a live owner"
    return live
  | _ => return live
end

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
    if let .name _ := e then
      if c.model.types.isResource ty then problem c n.toSite "owners cannot be copied or aliased"
      after ← takeNamed c ls after e
  return extend c ls after n ty

private def failReturn (c : Walk) (s : Site) (e : Expr) (live : List Duty) : Check Unit := do
  if sameState live c.expected then return
  if let .call t _ := e then
    if t.tagName == "Err" && sameState (live.filter (·.retained)) c.expected &&
        live.all (fun d => d.retained || d.policy.isSome) then
      modify fun p => {p with failures := p.failures.insert s.key ⟨cleanupOrder live⟩}
      return
  problem c s "ordinary return must consume the live owner and retain exactly the borrowed inputs"

private def returned (c : Walk) (ls : Locals) (s : Site) (e : Expr) (live : List Duty) : Check Unit := do
  let mut flow ← eval c ls live e
  if c.model.linear c.result then
    match e with
    | .name _ => flow ← takeNamed c ls flow e
    | .call .. => pure ()
    | _ => problem c s "owning return requires a named value or a complete constructor"
  if let some loan := c.residents.head? then
    unless c.residents.all (fun r => flow.any (fun d => d.identity == .inl r.parent)) do
      problem c s "return changes a live resident parent"
    unless residentReturnShape c.model.types c.result do
      problem c s "return from a resident arm requires a copyable result"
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
    if !c.residents.isEmpty && (st matches .usingOwner .. | .taskScope ..) then
      problem c s "close the lexical resident before entering an ownership or task scope"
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
      let entry ← eval c locals flow cond
      unless sameState flow entry do problem c s "loop header must preserve entry owner custody"
      let after ← block {c with loops := some flow} locals flow body
      if let some back := after then
        unless sameState back flow do problem c s "loop back edge must preserve entry owner custody"
    | .transfer _ =>
      if let some entry := c.loops then
        unless sameState flow entry do problem c s "loop control must preserve entry owner custody"
      return none
    | .unpack _ names e =>
      let ty := exprTy c locals e
      flow ← eval c locals flow e
      if c.model.linear ty && (e matches .name _) then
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
          let registered := c.model.types.residents[role]!
          let some checked := c.checked | problem c s "resident match requires checked Source metadata"
          let some call := checked.exprs[e.site.key]? | problem c s "resident call metadata is absent"
          let some sig := c.model.types.signatures[target.text]? | problem c s "resident signature is absent"
          unless call.call == some (.procedure target.text) && call.type == sig.result &&
              args.size == sig.params.size do problem c s "resident producer metadata differs"
          let some (.name root) := args[registered.parentInput]? | problem c s "resident parent must name its exact duty"
          let some binding := locals[root.text]? | problem c root.toSite "resident parent is unavailable"
          let identity : DutyId := .inl binding.token.toSite.key
          let some parent := flow.find? (·.identity == identity)
            | problem c root.toSite "resident parent is unavailable"
          unless parent.ty == registered.parent && c.model.types.isResource parent.ty &&
              !c.model.pending parent.ty &&
              (checked.origins[root.toSite.key]?).any (fun t => t.toSite.key == binding.token.toSite.key) do
            problem c root.toSite "resident match requires its exact ordinary finalized parent"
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
              let scope := {c with residents := fact :: c.residents, enclosingOwners := entry, residentAcquire := none}
              let exit ← block scope armLocals entry body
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
      let mut entry ← eval c locals flow e
      if c.model.linear ty then
        if let .name _ := e then entry ← takeNamed c locals entry e
      let mut alternatives := #[]
      for (tag,ns,body) in arms do
        let payload := ((c.model.types.alternatives ty).find? fun arm => arm.1 == tag.text).map (·.2) |>.getD #[]
        let mut armLocals := locals
        let mut armLive := entry
        for n in ns, p in payload do
          if n.text == "_" && c.model.linear p then problem c n.toSite "an owning payload cannot be discarded"
          let (ls',next) := extend c armLocals armLive n p
          armLocals := ls'; armLive := next
        let scope := if c.diagnosticProviders.isSome then
          {c with refusal := RefusalEvidence.select c.diagnosticProviders c.model.types c.checked ty e tag}
          else c
        let exit ← block scope armLocals armLive body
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

/-- Share typed call identities across modules. A requested single-owner
    inspection also follows transitive producers through recursive calls. -/
private structure Context where
  model : Model
  byName : Std.HashMap String CheckedFunction
  authored : Std.HashSet String
  produces : Std.HashSet String
  terminals : Std.HashSet String
  deriving Inhabited

private def prepare (units : Array (String × ParsedModule)) (types : TypeEnv)
    (typed : Array CheckedFunction) (inspect : Bool) : Context := Id.run do
  let model := Model.infer types
  let byName := Std.HashMap.ofList (typed.toList.map fun f => (f.decl.name.text,f))
  let mut incoming : Std.HashMap String (Array String) := {}
  let mut producers : Std.HashSet String := {}
  let mut authored : Std.HashSet String := {}
  let mut terminals : Std.HashSet String := {}
  for (_,m) in units do
    for d in m.declarations do
      let .function fd := d.value | continue
      let name := d.name.text
      let some sig := types.signatures[name]? | continue
      if !(fd.body matches .statements ..) &&
          (sig.params.zip sig.modes).any (fun ((_,t),mode) => mode == .take && model.pending t) then
        terminals := terminals.insert name
      unless inspect do continue
      if fd.body matches .statements .. then authored := authored.insert name
      if model.linear sig.result then producers := producers.insert name
      if let some fn := byName[name]? then
        for called in fn.calls do incoming := incoming.alter called fun xs => some ((xs.getD #[]).push name)
  return {model,byName,authored,produces := closure incoming producers,terminals}

private def checkModule (ctx : Context) (path : String) (m : ParsedModule)
    (singleOwner : Std.HashSet String) (diagnosticProviders : Option (Std.HashMap String Provider.CallPlan)) : Except String Plan := do
  let model := ctx.model
  let types := model.types
  let mut funcs := {}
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
    let .function fn := d.value | continue
    let .statements body := fn.body | continue
    let name := d.name.text
    let some sig := types.signatures[name]? | continue
    let walk : Walk := {path,model,fn,result := sig.result,checked := ctx.byName[name]?,
                        diagnosticProviders,
                        selected := singleOwner.contains name,authored := ctx.authored,
                        produces := ctx.produces,terminals := ctx.terminals}
    funcs := funcs.insert name (← analyzeFunction walk sig body)
  return ⟨model,funcs⟩

/-- First complete ordinary custody for the entire graph. A later unrelated loss
    must take precedence over a restrictive profile violation in an earlier unit. -/
def checkUnits (units : Array (String × ParsedModule)) (types : TypeEnv) (typed : Array CheckedFunction)
    (singleOwner : Std.HashSet String := {})
    (diagnosticProviders : Option (Std.HashMap String Provider.CallPlan) := none) : Except String (Array Plan) := do
  let ctx := prepare units types typed (!singleOwner.isEmpty)
  let plans ← units.mapM fun (path,m) => checkModule ctx path m singleOwner diagnosticProviders
  if singleOwner.isEmpty then return plans
  let mut found : Std.HashSet String := {}
  for (path,m) in units, plan in plans do
    for d in m.declarations do
      if !singleOwner.contains d.name.text then continue
      let some f := plan.functions[d.name.text]? | continue
      found := found.insert d.name.text
      if let some s := f.profileViolation then
        failAt path s "S_SCOPE" "the selected single-owner function may hold one duty and cannot call an acquiring helper while it is live"
  if let some unknown := singleOwner.toList.find? (!found.contains ·) then
    throw s!"single_owner_functions names an unknown checked function '{unknown}'"
  return plans

def check (path : String) (m : ParsedModule) (types : TypeEnv) (typed : Array CheckedFunction := #[])
    (singleOwner : Std.HashSet String := {}) : Except String Plan := do
  return (← checkUnits #[(path,m)] types typed singleOwner)[0]!

def analyze (path : String) (m : ParsedModule) : Except String Plan :=
  check path m (declarationTypes m)

end Vive.Surface.Ownership
