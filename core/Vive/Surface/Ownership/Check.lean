-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Ownership.RefusalEvidence

namespace Vive.Surface.Ownership

private structure Walk where
  path : String
  types : TypeEnv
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
  /-- Lexical residents and borrowed parameters both retain the original binding. -/
  anchors : SiteMap (Nat × Nat) := {}
  deriving Inhabited

@[noinline] private def expectedWalk (c : Walk) (expected : List Duty) : Walk :=
  {c with expected}

private structure Local where
  token : Token
  type : Ty
  deriving Inhabited

private abbrev Locals := Std.HashMap String Local
private abbrev Check := StateT FunctionPlan (Except String)

/-- A checked occurrence names its original binder, even inside a
    shadowing pattern or loop. Only raw analysis needs a lexical table. -/
private def localAt? (c : Walk) (ls : Locals) (t : Token) : Option Local :=
  match c.checked with
  | none => ls[t.text]?
  | some f => do
    let key := t.toSite.key
    return ⟨← f.origins[key]?, ← f.bindings[key]?⟩

private def declareLocal (c : Walk) (ls : Locals) (n : Token) (ty : Ty) : Locals :=
  if c.checked.isSome then ls else ls.insert n.text ⟨n,ty⟩

private def problem (c : Walk) (s : Site) (message : String) (code := "S_RESOURCE") : Check α :=
  liftM <| failAt c.path s code message

private def exprTy (c : Walk) (locals : Locals) (e : Expr) : Ty := Id.run do
  if let some item := c.checked.bind (fun f => f.exprs[e.site.key]?) then return item.type
  match e with
  | .name t => return ((localAt? c locals t).map (·.type)).getD (.named "")
  | .call t _ =>
    if let some sig := c.types.signatures[t.text]? then return sig.result
    return .named t.text
  | .propagate _ x => if let .result ok _ := exprTy c locals x then return ok else return .named ""
  | _ => return .named ""

private def takeDuty (c : Walk) (s : Site) (live : List Duty) (identity : DutyId)
    (target : Option (Token × String × String) := none) : Check (List Duty) := do
  let some atName := live.find? (fun d => d.identity == identity)
    | problem c s "owner is unavailable or already consumed"
  if c.residents.any (fun loan => identity == .inl loan.parent) then
    problem c s "the parent cannot be edited or taken while its resident is live"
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
      guard (c.types.finalizer? atName.ty == some callee)
      RefusalEvidence.explain c.path checked.decl.name.text refusal s invocation formal plan c.types live atName top
    if let some d := details then
      liftM <| (failAt c.path s "S_RESOURCE" message : Except String Unit).mapError (Operations.Diagnostics.withDetails · d)
    else problem c s message
  return live.filter (fun d => d.identity != atName.identity)

private def takeNamed (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : Check (List Duty) := do
  let .name t := e | problem c e.site "move requires a named owner"
  let some v := localAt? c ls t | problem c t.toSite "owner is unavailable or already consumed"
  takeDuty c t.toSite live (.inl v.token.toSite.key)

/-- All arguments are evaluated before the call. Recheck the resolved
    duty at that point: a later argument may have already consumed it. -/
private def ownerActual (c : Walk) (ls : Locals) (live : List Duty)
    (actual : Expr) (temp : Option OperandTemp) (mode : ParamMode) : Check DutyId := do
  if let some operand := temp then return .inr operand.identity
  let .name name := actual | problem c actual.site "an owner argument must name its binding"
  let some binding := localAt? c ls name | problem c actual.site "owner is unavailable or already consumed"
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
  guard (mode == .take && c.types.isLinear formal && (arg matches .call .. | .propagate ..))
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
    unless c.types.isLinear ty && !c.types.residents.contains ty.spelling do continue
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
  if c.selected && ((live.foldl (fun n d => n + c.types.ownerCount d.ty) 0 + c.types.ownerCount result > 1) || helper) then
    modify fun p => {p with profileViolation := p.profileViolation <|> some s}

private def closure (incoming : Std.HashMap String (Array String)) (seeds : Std.HashSet String) : Std.HashSet String := Id.run do
  let mut marked := seeds
  let mut pending := seeds.toList
  while !pending.isEmpty do
    let called := pending.head!; pending := pending.tail!
    for caller in incoming.getD called #[] do
      if !marked.contains caller then marked := marked.insert caller; pending := caller :: pending
  return marked

/-- Match each iterator to the declaration identity of its actual parent.
    Shadowing and equal nominal types cannot substitute another deque. -/
private def checkResidents (c : Walk) (t : Token) (args : Array Expr)
    (sig : FunctionType) (inputs : Array ResidentInput) : Check Unit := do
  let mut seen := []
  for input in inputs do
    let parent := args[input.parentInput]!
    let iterator := args[input.residentInput]!
    let origin := fun (arg : Expr) => c.checked.bind fun f => f.origins[arg.site.key]?.map (·.toSite.key)
    let some binder := origin iterator
      | problem c iterator.site "resident argument must name its binding"
    let some root := c.anchors[binder]?
      | problem c iterator.site "resident operation requires an active resident iterator"
    unless origin parent == some root do
      problem c parent.site "iterator argument belongs to a different parent"
    if seen.contains binder then problem c t.toSite "iterator arguments must be distinct"
    seen := binder :: seen
    if sig.modes[input.residentInput]! == .edit &&
        c.fn.params.any (fun p => p.mode == .view && p.name.toSite.key == binder) then
      problem c iterator.site "a view resource cannot be passed for edit or take"

private partial def eval (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) : Check (List Duty) := do
  match e with
  | .name t =>
    if let some v := localAt? c ls t then
      if c.types.residents.contains v.type.spelling then
        problem c t.toSite "a resident cannot be copied or moved"
      if c.types.isLinear v.type then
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
    let variants := c.types.alternatives input.type
    unless copyableMatchResult c.types result.type && c.types.isOutcome input.type &&
        !variants.isEmpty && variants.all (fun a => a.2.all (copyableMatchField c.types)) do
      problem c t.toSite "resource matches require a closed copyable result and scalar or validated record payloads" "S_UNSUPPORTED"
    let entry ← eval c ls live value
    unless sameState live entry do problem c value.site "scalar match scrutinee changes owner custody"
    for (tag,names,_,arm) in arms do
      let some (_,fields) := variants.find? (·.1 == tag.text)
        | problem c tag.toSite "unknown scalar match alternative" "S_MATCH"
      unless names.size == fields.size do problem c tag.toSite "scalar match payload arity differs" "S_MATCH"
      for name in names, field in fields do
        if name.text != "_" then
          unless checked.bindings[name.toSite.key]? == some field do
            problem c name.toSite "scalar match payload metadata differs" "S_UNSUPPORTED"
      unless sameState entry (← eval c ls entry arm) do
        problem c arm.site "scalar match arm changes owner custody"
    return entry
  | .field (.name token) field =>
    if let some binding := localAt? c ls token then
      if let some role := c.types.residents[binding.type.spelling]? then
        if field.text == "value" && role.kind != .word then
          problem c field.toSite "anchored residents have no value projection"
        let some loan := c.residents.find? (·.binder == binding.token.toSite.key)
          | problem c field.toSite "resident projection is outside its lexical arm"
        unless field.text == "value" && loan.binder == binding.token.toSite.key &&
            loan.role == binding.type.spelling && live.any (fun d => d.identity == .inl loan.parent) do
          problem c field.toSite "resident projection requires its exact live parent and binding"
        return live
      if c.types.isLinear (exprTy c ls e) then
        problem c field.toSite "unpack the owning record to transfer a field"
    eval c ls live (.name token)
  | .field a field =>
    if c.types.isLinear (exprTy c ls a) then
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
    if ["+","-","*"].contains t.text && before.any (fun d => !d.retained && c.types.isPending d.ty) then
      problem c t.toSite "a modeled trap cannot abandon a pending duty; consume it before this operation"
    return after
  | .propagate t a =>
    let mut after ← eval c ls live a
    if a matches .name _ then
      if c.types.isLinear (exprTy c ls a) then after ← takeNamed c ls after a
    propagateExit c t.toSite after
    return after
  | .call t args =>
    if c.types.residentProducers.contains t.text && c.residentAcquire != some t.toSite.key then
      problem c t.toSite "a resident producer requires a direct lexical match"
    let resolution := c.checked.bind fun f => f.exprs[e.site.key]?.bind (·.call)
    let signature := match resolution with
      | some (.procedure n) => c.types.signatures[n]?
      | none => c.types.signatures[t.text]?
      | _ => none
    let payload := match resolution with
      | some (.alternative ty ordinal) => (c.types.alternatives ty)[ordinal]!.2
      | some (.record ty) => (c.types.fields ty).map (·.2)
      | _ => #[]
    if let some (.alternative ty _) := resolution then
      if c.types.ownerTypes.contains ty.spelling then
        problem c t.toSite "only the provider may construct its opaque stored outcome" "S_VISIBILITY"
    let residents := c.types.residentInputs.getD t.text #[]
    if let some sig := signature then
      checkResidents c t args sig residents
      for mode in sig.modes, arg in args do
        let .name name := arg | continue
        let some binding := localAt? c ls name | continue
        if mode != .view && c.residents.any (fun loan => loan.parent == binding.token.toSite.key) then
          problem c arg.site "the parent cannot be edited or taken while its resident is live"
    let mut after := live
    let formals := signature.map (fun sig => sig.params.map (·.2)) |>.getD payload
    let modes := signature.map (·.modes) |>.getD (Array.replicate payload.size .take)
    let mut operands : Array (Option OperandTemp) := #[]
    for (a,i) in args.zipIdx do
      unless signature.isSome && residents.any (·.residentInput == i) do
        after ← eval c ls after a
      let temporary : Option OperandTemp := do
        operandTemp? c t i (← formals[i]?) (← modes[i]?) a
      if let some temp := temporary then
        after := {source := a.site.token temp.ty.spelling, ty := temp.ty, operand := some temp.identity} :: after
      operands := operands.push temporary
    if operands.any Option.isSome then
      modify fun p => {p with operands := p.operands.insert t.toSite.key operands}
    if let some sig := signature then
      if after.any (fun d => !d.retained && c.types.isPending d.ty) && !c.terminals.contains t.text then
        problem c t.toSite "only the checked terminal may be called while this duty is pending"
      let helperWithLive := c.authored.contains t.text && !after.isEmpty
      let target := do
        let _ ← c.refusal
        let .procedure name ← resolution | none
        let #[(formal,_)] := sig.params | none
        return (t,name,formal)
      after ← transfer c ls after (sig.params.map (·.2)) sig.modes args operands target
      if c.produces.contains t.text && !c.types.residentProducers.contains t.text then
        remember c t.toSite after sig.result helperWithLive
    else if c.types.domains.contains t.text && live.any (fun d => !d.retained && c.types.isPending d.ty) then
      problem c t.toSite "a modeled trap cannot abandon a pending duty; consume it before this operation"
    else if payload.any c.types.isLinear then
      after ← transfer c ls after payload modes args operands
    else if resolution.isNone && c.types.records.contains t.text && c.types.isLinear (.named t.text) then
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

private def extend (c : Walk) (ls : Locals) (live : List Duty) (n : Token) (ty : Ty)
    (policy : Option FailurePolicy := none) : Locals × List Duty := Id.run do
  let vars := declareLocal c ls n ty
  return (vars, if c.types.isLinear ty then {source := n, ty, policy} :: live else live)

/-- An underscore discards a copyable pattern field. In an ordinary
    declaration it is a local name with the same duties as any other. -/
private def extendPattern (c : Walk) (ls : Locals) (live : List Duty)
    (names : Array Token) (fields : Array Ty) (kind := "payload") : Check (Locals × List Duty) := do
  let mut scope := (ls,live)
  for n in names, ty in fields do
    if n.text == "_" then
      if c.types.isLinear ty then problem c n.toSite s!"an owning {kind} cannot be discarded"
    else scope := extend c scope.1 scope.2 n ty
  return scope

private def applyBinding (c : Walk) (ls : Locals) (live : List Duty) (n : Token) (e : Expr)
    (annotation : Option Token := none) : Check (Locals × List Duty) := do
  let ty := match c.checked with
    | some f => f.bindingType n
    | none => (annotation.map fun t => c.types.asType t.text).getD (exprTy c ls e)
  let mut after ← eval c ls live e
  if c.types.isLinear ty then
    if let .name _ := e then
      if c.types.isResource ty then problem c n.toSite "owners cannot be copied or aliased"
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
  if c.types.isLinear c.result then
    match e with
    | .name _ => flow ← takeNamed c ls flow e
    | .call .. => pure ()
    | _ => problem c s "owning return requires a named value or a complete constructor"
  if let some loan := c.residents.head? then
    unless c.residents.all (fun r => flow.any (fun d => d.identity == .inl r.parent)) do
      problem c s "return changes a live resident parent"
    unless c.types.isLinear c.result || residentReturnShape c.types c.result do
      problem c s "return from a resident arm requires an independent result"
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
    match st with
    | .ret _ none =>
      unless sameState flow c.expected do problem c s "return leaves outstanding owner duties"
      return none
    | .ret _ (some e) => returned c locals s e flow; return none
    | .bind n annotation e =>
      let (ls',next) ← applyBinding c locals flow n e annotation
      locals := ls'; flow := next
    | .assign n e =>
      if let some dest := localAt? c locals n then
        if c.types.isLinear dest.type then problem c n.toSite "an owner cannot be replaced by assignment"
      flow ← eval c locals flow e
    | .assignField n _ e =>
      if let some dest := localAt? c locals n then
        if c.types.isLinear dest.type then problem c n.toSite "owned product fields cannot be assigned"
      flow ← eval c locals flow e
    | .usingOwner p n e =>
      let some policy := FailurePolicy.ofString? p.text
        | problem c p.toSite "failure scope requires an explicit keep or replace policy" "S_SCOPE"
      let .result ownerType errorType := exprTy c locals e
        | problem c n.toSite "failure scope requires a direct owner acquisition" "S_SCOPE"
      unless c.types.isResource ownerType && !c.types.isPending ownerType do
        problem c n.toSite "failure scope requires a synchronous owner acquisition" "S_SCOPE"
      let .result _ enclosingError := c.result | problem c s "failure scopes require a scalar Result return contract" "S_SCOPE"
      unless errorType == enclosingError do problem c s "acquisition and enclosing error contracts must match exactly" "S_SCOPE"
      if let .named resource := ownerType then
        if let some (some finalizer) := c.types.resources[resource]? then
          if let some signature := c.types.signatures[finalizer]? then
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
      let loopLocals := match st, c.checked with
        | .count n .., none => declareLocal c locals n (exprTy c locals cond)
        | _, _ => locals
      let after ← block {c with loops := some flow} loopLocals flow body
      if let some back := after then
        unless sameState back flow do problem c s "loop back edge must preserve entry owner custody"
    | .transfer _ =>
      if let some entry := c.loops then
        unless sameState flow entry do problem c s "loop control must preserve entry owner custody"
      return none
    | .unpack _ names e =>
      let ty := exprTy c locals e
      flow ← eval c locals flow e
      if c.types.isLinear ty && (e matches .name _) then
        flow ← takeNamed c locals flow e
      let (ls',next) ← extendPattern c locals flow names ((c.types.fields ty).map (·.2)) "field"
      locals := ls'; flow := next
    | .patternBind tag names v bad =>
      let ty := exprTy c locals v
      let entry ← eval c locals flow v
      let exit ← block c locals entry bad
      if exit.isSome then problem c tag.toSite "a failed pattern must leave its enclosing block" "S_MATCH"
      let payload := ((c.types.alternatives ty).find? fun arm => arm.1 == tag.text).map (·.2) |>.getD #[]
      let (ls',next) ← extendPattern c locals entry names payload
      locals := ls'; flow := next
    | .matchValue _ e arms =>
      if let .call target args := e then
        if let some role := c.types.residentProducers[target.text]? then
          let registered := c.types.residents[role]!
          let some checked := c.checked | problem c s "resident match requires checked Source metadata"
          let some call := checked.exprs[e.site.key]? | problem c s "resident call metadata is absent"
          let some sig := c.types.signatures[target.text]? | problem c s "resident signature is absent"
          unless call.call == some (.procedure target.text) && call.type == sig.result &&
              args.size == sig.params.size do problem c s "resident producer metadata differs"
          let some (.name root) := args[registered.parentInput]? | problem c s "resident parent must name its exact duty"
          let some binding := localAt? c locals root | problem c root.toSite "resident parent is unavailable"
          let identity : DutyId := .inl binding.token.toSite.key
          let some parent := flow.find? (·.identity == identity)
            | problem c root.toSite "resident parent is unavailable"
          unless parent.ty == registered.parent && c.types.isResource parent.ty &&
              !c.types.isPending parent.ty do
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
              let scope := {c with residents := fact :: c.residents, residentAcquire := none,
                                   anchors := c.anchors.insert fact.binder fact.parent}
              let exit ← block scope locals entry body
              alternatives := alternatives.push exit
            else
              let .result _ err := sig.result | problem c s "resident result must be a Result"
              let (armLocals,armLive) ← extendPattern c locals entry names #[err]
              alternatives := alternatives.push (← block c armLocals armLive body)
          let some next <- join c s alternatives | return none
          flow := next
          continue
      let ty := exprTy c locals e
      let mut entry ← eval c locals flow e
      if c.types.isLinear ty then
        if let .name _ := e then entry ← takeNamed c locals entry e
      let mut alternatives := #[]
      for (tag,ns,body) in arms do
        let payload := ((c.types.alternatives ty).find? fun arm => arm.1 == tag.text).map (·.2) |>.getD #[]
        let (armLocals,armLive) ← extendPattern c locals entry ns payload
        let scope := if c.diagnosticProviders.isSome then
          {c with refusal := RefusalEvidence.select c.diagnosticProviders c.types c.checked ty e tag}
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
    ls := declareLocal c ls p.name ty
    if c.types.isLinear ty then
      initial := {source := p.name, ty, retained := p.mode != .take} :: initial
  let mut anchors := {}
  if let some checked := c.checked then
    for input in c.types.residentInputs.getD checked.decl.name.text #[] do
      let parent := c.fn.params[input.parentInput]!.name.toSite.key
      anchors := anchors.insert c.fn.params[input.residentInput]!.name.toSite.key parent
  let c := expectedWalk {c with anchors} (initial.filter (·.retained))
  let (endState,plan) ← (block c ls initial statements).run {}
  if let some flow := endState then
    unless sameState flow c.expected do
      failAt c.path ((c.fn.params[0]?.map (·.name.toSite)).getD default)
        "S_RESOURCE" "function exit leaves outstanding owner duties"
  return plan

/-- Share typed call identities across modules. A requested single-owner
    inspection also follows transitive producers through recursive calls. -/
private structure Context where
  types : TypeEnv
  byName : Std.HashMap String CheckedFunction
  authored : Std.HashSet String
  produces : Std.HashSet String
  terminals : Std.HashSet String
  deriving Inhabited

private def prepare (units : Array (String × ParsedModule)) (types : TypeEnv)
    (typed : Array CheckedFunction) (inspect : Bool) : Context := Id.run do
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
          (sig.params.zip sig.modes).any (fun ((_,t),mode) => mode == .take && types.isPending t) then
        terminals := terminals.insert name
      unless inspect do continue
      if fd.body matches .statements .. then authored := authored.insert name
      if types.isLinear sig.result then producers := producers.insert name
      if let some fn := byName[name]? then
        for called in fn.calls do incoming := incoming.alter called fun xs => some ((xs.getD #[]).push name)
  return {types,byName,authored,produces := closure incoming producers,terminals}

private def checkModule (ctx : Context) (singleOwner : Std.HashSet String)
    (diagnosticProviders : Option (Std.HashMap String Provider.CallPlan)) (plans : Plans)
    (source : String × ParsedModule) : Except String Plans := do
  let (path,m) := source
  let types := ctx.types
  checkOutcomes path m types
  for d in m.declarations do
    let t := Ty.named d.name.text
    if let .resource (some close) := d.value then
      unless (types.signatures[close.text]?).any (fun sig =>
        sig.params.size == 1 && sig.params[0]?.any (fun p => p.2 == t) && sig.modes[0]? == some .take &&
          (sig.result matches .result ..)) do
        failAt path close.toSite "S_RESOURCE" "resource finalizer must consume exactly this resource on both exits"
      if let some sig := types.signatures[close.text]? then
        if types.isLinear sig.result then
          failAt path close.toSite "S_RESOURCE"
            "resource finalizer must consume its owner without returning an owned value on either exit"
  if types.resources.isEmpty then return plans
  let mut plans := plans
  for d in m.declarations do
    let .function fn := d.value | continue
    let .statements body := fn.body | continue
    let name := d.name.text
    let some sig := types.signatures[name]? | continue
    let walk : Walk := {path,types,fn,result := sig.result,checked := ctx.byName[name]?,
                        diagnosticProviders,
                        selected := singleOwner.contains name,authored := ctx.authored,
                        produces := ctx.produces,terminals := ctx.terminals}
    plans := plans.insert name (← analyzeFunction walk sig body)
  return plans

/-- First complete ordinary custody for the entire graph. A later unrelated loss
    must take precedence over a restrictive profile violation in an earlier unit. -/
def checkUnits (units : Array (String × ParsedModule)) (checked : CheckedModule)
    (singleOwner : Std.HashSet String := {})
    (diagnosticProviders : Option (Std.HashMap String Provider.CallPlan) := none) : Except String Plans := do
  let ctx := prepare units checked.types checked.functions (!singleOwner.isEmpty)
  let plans ← units.foldlM (checkModule ctx singleOwner diagnosticProviders) {}
  if singleOwner.isEmpty then return plans
  for (path,m) in units do
    for d in m.declarations do
      if !singleOwner.contains d.name.text then continue
      let some f := plans[d.name.text]? | continue
      if let some s := f.profileViolation then
        failAt path s "S_SCOPE" "the selected single-owner function may hold one duty and cannot call an acquiring helper while it is live"
  if let some unknown := singleOwner.toList.find? (!plans.contains ·) then
    throw s!"single_owner_functions names an unknown checked function '{unknown}'"
  return plans

/-- Inspect raw statements using the same nominal layouts as the typed walk.
    Private signatures with inferred positions still need their bodies checked. -/
def analyze (path : String) (m : ParsedModule) : Except String Plans := do
  let units := #[(path,m)]
  let mut types ← Elaboration.environment units
  for d in m.declarations do
    let .function f := d.value | continue
    if types.signatures.contains d.name.text then continue
    let resolve := fun (t : Option TypeRef) => (t.map types.resolve).getD (.named "")
    let params := f.params.map fun p => (p.name.text,resolve p.type)
    let sig := {params, result := resolve f.result, modes := f.params.map (·.mode)}
    types := {types with signatures := types.signatures.insert d.name.text sig}
  checkUnits units {types, functions := #[]}

end Vive.Surface.Ownership
