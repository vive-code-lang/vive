-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Effects
import Vive.Surface.Elaboration.Environment
import Vive.Surface.CheckedIndex
import Vive.Surface.Ownership.Check.Expressions

/-! Track custody across statements, join continuing paths and check all linked units. -/
namespace Vive.Surface.Ownership
open Check

private def join (c : Walk) (s : Site) (flows : Array (Option (List Duty))) : CheckM (Option (List Duty)) := do
  let continuing := flows.filterMap id
  let some first := continuing[0]? | return none
  unless continuing.all (sameState first) do problem c s "continuing branches disagree about owner custody"
  return some first

private def extend (c : Walk) (ls : Locals) (live : List Duty) (n : Token) (ty : Ty)
    (policy : Option FailurePolicy := none) : Locals × List Duty := Id.run do
  let vars := declareLocal c ls n ty
  return (vars, if c.types.isLinear ty then {source := n, ty, custody := .owned policy} :: live else live)

/-- An underscore discards a copyable pattern field. In an ordinary
    declaration it is a local name with the same duties as any other. -/
private def extendPattern (c : Walk) (ls : Locals) (live : List Duty)
    (names : Array Token) (fields : Array Ty) (kind := "payload") : CheckM (Locals × List Duty) := do
  let mut scope := (ls,live)
  for n in names, ty in fields do
    if n.text == "_" then
      if c.types.isLinear ty then problem c n.toSite s!"an owning {kind} cannot be discarded"
    else scope := extend c scope.1 scope.2 n ty
  return scope

private def applyBinding (c : Walk) (ls : Locals) (live : List Duty) (n : Token) (e : Expr)
    (annotation : Option Token := none) : CheckM (Locals × List Duty) := do
  let ty := match c.checked with
    | some f => f.bindingType n
    | none => (annotation.map fun t => c.types.asType t.text).getD (exprTy c ls e)
  let mut after ← eval c ls live e
  if c.types.isLinear ty then
    if let .name _ := e then
      if c.types.isResource ty then problem c n.toSite "owners cannot be copied or aliased"
      after ← takeNamed c ls after e
  return extend c ls after n ty

private def returned (c : Walk) (ls : Locals) (s : Site) (e : Expr) (live : List Duty) : CheckM Unit := do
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
  let failure := match e with | .call tag _ => tag.tagName == "Err" | _ => false
  checkExit c s flow failure "ordinary return must consume the live owner and retain exactly the borrowed inputs"

private def openOutcome (c : Walk) (ls : Locals) (live : List Duty) (e : Expr) (ty : Ty) :
    CheckM (List Duty) := do
  let entry ← eval c ls live e
  if c.types.isLinear ty && (e matches .name _) then takeNamed c ls entry e else pure entry

private partial def block (c : Walk) (ls : Locals) (live : List Duty) (stmts : Array Stmt) :
    CheckM (Option (List Duty)) := do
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
      if let some finalizer := c.types.finalizer? ownerType then
        if let some (Ty.result _ cleanupError) := c.types.signatures[finalizer]?.map FunctionType.result then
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
      let entry ← openOutcome c locals flow v ty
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
      let entry ← openOutcome c locals flow e ty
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

@[noinline] private def expectedWalk (c : Walk) (expected : List Duty) : Walk :=
  {c with expected}

private def analyzeFunction (c : Walk) (sig : FunctionType) (statements : Array Stmt) : Except String FunctionPlan := do
  let mut ls := {}
  let mut initial := []
  for p in c.fn.params, named in sig.params do
    let ty := named.2
    ls := declareLocal c ls p.name ty
    if c.types.isLinear ty then
      let custody := if p.mode == .take then Custody.owned none else .borrowed p.mode
      initial := {source := p.name, ty, custody} :: initial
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

private def prepare (units : Array (String × ParsedModule)) (checked : CheckedModule)
    (inspect : Bool) (diagnosticProviders : Option (Std.HashMap String Provider.CallPlan)) : Except String Context := do
  let types := checked.types
  let byName := checkedIndex checked.functions
  let mut roots := []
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
      if types.isLinear sig.result then roots := name :: roots
  let mut produces := {}
  if !roots.isEmpty then
    let callers := Effects.callers checked.functions
    let reached ← Analysis.Reachable.foldFromRoots roots id
      (fun name => .ok (callers.getD name [])) (fun _ _ => ()) ()
    produces := reached.members
  return {types,byName,authored,produces,terminals,diagnosticProviders}

private def checkModule (ctx : Context) (singleOwner : Std.HashSet String) (plans : Plans)
    (source : String × ParsedModule) : Except String Plans := do
  let (path,m) := source
  let types := ctx.types
  checkOutcomes path m types
  for d in m.declarations do
    let .resource (some close) := d.value | continue
    let some sig := types.signatures[close.text]?.filter (fun sig =>
      sig.params.size == 1 && sig.params[0]!.2 == .named d.name.text &&
      sig.modes[0]? == some .take && (sig.result matches .result ..))
      | failAt path close.toSite "S_RESOURCE" "resource finalizer must consume exactly this resource on both exits"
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
    let walk : Walk := {toContext := ctx, path, fn, result := sig.result,
                        checked := ctx.byName[name]?, selected := singleOwner.contains name}
    plans := plans.insert name (← analyzeFunction walk sig body)
  return plans

/-- First complete ordinary custody for the entire graph. A later unrelated loss
    must take precedence over a restrictive profile violation in an earlier unit. -/
def checkUnits (units : Array (String × ParsedModule)) (checked : CheckedModule)
    (singleOwner : Std.HashSet String := {})
    (diagnosticProviders : Option (Std.HashMap String Provider.CallPlan) := none) : Except String Plans := do
  let ctx ← prepare units checked (!singleOwner.isEmpty) diagnosticProviders
  let plans ← units.foldlM (checkModule ctx singleOwner) {}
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
