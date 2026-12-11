-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.CheckedIndex
import Vive.Surface.Driver.Wire
import Vive.Surface.Ownership.Model

namespace Vive.Surface.Authoring
open Lean

private structure Binding where
  type? : Option Ty
  ref : Json
  deriving Inhabited

private abbrev Env := Std.HashMap String Binding

private def headSpan (t : Token) := toJson #[t.line,t.column,t.line,t.column+t.text.length]

private def stmtKind : Stmt → String
  | .ret .. => "return" | .bind .. => "bind" | .assign .. => "assign"
  | .branch .. => "if" | .loop .. => "while" | .count .. => "for"
  | .transfer tok => tok.text | .matchValue .. => "match" | .patternBind .. => "pattern_bind"
  | .usingOwner .. => "failure_scope" | .unpack .. => "unpack" | .capture .. => "view"
  | .store .. => "store" | .assignField .. => "assign_field" | .taskScope .. => "scope"

private structure SiteState where
  bindings : Array Json := #[]
  statements : Array Json := #[]
  statementCount : Nat := 0
  refs : SiteMap Json := {}
  callScopes : Std.HashMap String Env := {}
  deriving Inhabited

private structure Index where
  fn : Json
  checked : CheckedFunction
  heads : SiteMap Token
  plan : Option Ownership.FunctionPlan
  types : TypeEnv
  focus? : Option (Nat × Nat) := none
  expected : Array Json := #[]
  targets : Std.HashSet String := {}

private def declare (ix : Index) (env : Env) (t : Token) (mode : Option String := none)
    (ty : Option Ty := none) : StateM SiteState Env := do
  let s ← get
  let nativeType := ty <|> ix.checked.bindings[t.toSite.key]?
  if !ix.targets.isEmpty then return env.insert t.text ⟨nativeType,.null⟩
  let ref := Json.mkObj [("function",ix.fn),("ordinal",toJson s.bindings.size),("name_span",headSpan t),
                          ("name",toJson t.text),("type",toJson (nativeType.map Ty.spelling)),("mode",toJson mode)]
  set {s with refs := s.refs.insert t.toSite.key ref, bindings := s.bindings.push ref}
  return env.insert t.text ⟨nativeType,ref⟩

private def declareFields (ix : Index) (env : Env) (names : Array Token) : StateM SiteState Env :=
  names.foldlM (fun scope n => if n.text == "_" then pure scope else declare ix scope n) env

private def liveAt (ix : Index) (s : Site) (state : SiteState) : Option (Array (Json × Ownership.Duty)) := do
  let some plan := ix.plan | return #[]
  let duties ← plan.entries[s.key]?
  duties.toArray.mapM fun duty => return (← state.refs[duty.source.toSite.key]?,duty)

private partial def indexExpr (ix : Index) (e : Expr) (outer : Env) : StateM SiteState Unit := do
  match e with
  | .matchValue _ value arms =>
    indexExpr ix value outer
    for (_,names,_,arm) in arms do
      indexExpr ix arm (← declareFields ix outer names)
  | .call name args =>
    if ix.targets.contains name.text then
      modify fun s => {s with callScopes := s.callScopes.insert name.text outer}
    for arg in args do indexExpr ix arg outer
  | .unary _ e | .field e _ | .propagate _ e | .awaitTask _ e => indexExpr ix e outer
  | .binary _ a b | .index a _ b => indexExpr ix a outer; indexExpr ix b outer
  | .window a _ b c => indexExpr ix a outer; indexExpr ix b outer; indexExpr ix c outer
  -- Spawn bodies contain only a direct call, with no local bindings.
  | .spawn .. | .name _ | .literal .. | .boolean .. => pure ()

private def operands : Stmt → Array Expr
  | .bind _ _ e | .assign _ e | .assignField _ _ e | .capture _ e |
      .unpack _ _ e | .usingOwner _ _ e => #[e]
  | .store _ a b => #[a,b]
  | .ret _ e => e.toArray
  | .branch e .. | .loop e _ | .count _ e _ | .patternBind _ _ e _ | .matchValue _ e _ => #[e]
  | .taskScope .. | .transfer _ => #[]

private def noteStatement (ix : Index) (env : Env) (loop : Json) (indexType : Option Ty)
    (st : Stmt) : StateM SiteState (Json × Option (Array Json)) := do
    if !ix.targets.isEmpty then return (.null, none)
    let s ← get
    let t := ix.heads.getD (st.site.line,st.site.column) (st.site.token (stmtKind st))
    let ref := Json.mkObj [("function",ix.fn),("ordinal",toJson s.statementCount),
                          ("head_span",headSpan t),("kind",toJson (stmtKind st))]
    let live := liveAt ix st.site s
    let owners := live.map fun ls => ls.map (·.1)
    let s := {s with statementCount := s.statementCount + 1}
    -- Inner sites still refer to the enclosing loop and its entry owners.
    if ix.focus?.any (· != t.toSite.key) then
      set s
      return (ref,owners)
    let trap := live.map fun ls => ls.map fun (owner,duty) =>
      let action := if duty.retained then some "retain-to-caller" else
        (ix.types.finalizer? duty.ty)
      Json.mkObj [("owner",owner),("action",toJson action),
        ("authority",toJson (if duty.retained then "retained-input" else "owning-caller"))]
    let mut refs := #[]
    let mut shadows := []
    let mut names := ix.types.alternatives ix.checked.result |>.flatMap (·.2)
    names := names.push ix.checked.result
    if let some ty := indexType then names := names.push ty
    for r in (owners.getD #[] ++ ix.expected ++ ((loop.getObjValAs? (Array Json) "entry_requires").toOption.getD #[])) do
      unless refs.contains r do refs := refs.push r
    for (r,duty) in live.getD #[] do
      if let some ⟨_,visible⟩ := env[duty.source.text]? then
        if visible != r then
          shadows := (duty.source.text,visible)::shadows
          unless refs.contains visible do refs := refs.push visible
    for r in refs do
      if let .ok name := r.getObjValAs? String "type" then names := names.push (.named name)
    let mut domains := []
    for ty in names do
      if let some domain := ix.types.domain ty then
        domains := (ty.spelling,Json.arr #[Driver.integerJson domain.lower,Driver.integerJson domain.upper])::domains
    let visible := env.fold (fun rows n b => (n,b.ref) :: rows) []
    let fields := [("visible",Json.mkObj visible),("live",toJson owners),
      ("function_return_requires",toJson ix.expected),("trap_duty",toJson trap),("loop",loop),
      ("bindings",toJson refs),("name_resolution",Json.mkObj shadows),("return_contract",Driver.typeJson ix.checked.result),
      ("domains",Json.mkObj domains),("core_admission","not-run")]
    set {s with statements := s.statements.push (ref.mergeObj (Json.mkObj fields))}
    return (ref, owners)

private partial def indexBlock (ix : Index) (block : Array Stmt) (outer : Env) (loop : Json) (indexType : Option Ty) :
    StateM SiteState Env := do
  let mut env := outer
  for st in block do
    for e in operands st do indexExpr ix e env
    let (ref,owners) ← noteStatement ix env loop indexType st
    match st with
    | .bind t .. | .usingOwner _ t _ | .capture t _ => env ← declare ix env t
    | .unpack _ ts _ => env ← declareFields ix env ts
    | .patternBind _ ts _ failure =>
      discard <| indexBlock ix failure env loop indexType
      env ← declareFields ix env ts
    | .branch _ yes no =>
      discard <| indexBlock ix yes env loop indexType
      discard <| indexBlock ix no env loop indexType
    | .count n _ body =>
      let inside ← declare ix env n
      discard <| indexBlock ix body inside (Json.mkObj [("site",ref),("kind","for"),("entry_requires",toJson owners)]) ix.checked.bindings[n.toSite.key]?
    | .loop _ body =>
      discard <| indexBlock ix body env (Json.mkObj [("site",ref),("kind","while"),("entry_requires",toJson owners)]) none
    | .matchValue _ _ arms =>
      for (_,params,body) in arms do
        let inner ← declareFields ix env params
        discard <| indexBlock ix body inner loop indexType
    | .taskScope _ body => discard <| indexBlock ix body env loop indexType
    | _ => pure ()
  return env

private def indexFunction (ix : Index) (decl : FunctionDecl) (body : Array Stmt) : SiteState := Id.run do
  let init : StateM SiteState Unit := do
    let mut env := {}
    let mut expected := #[]
    for p in decl.params, (_,ty) in ix.checked.params do
      env ← declare ix env p.name (if p.mode == .value then none else some p.mode.spelling) (some ty)
      if p.mode != .take && ix.types.isLinear ty then expected := expected.push (env.get! p.name.text).ref
    discard <| indexBlock {ix with expected := expected.reverse} body env Json.null none
  return (init.run {}).2

/-- Each editor placeholder is a distinct call. Reuse the lexical walk for
    match arms, loop bindings and shadowing without generating statement reports. -/
def callScopes (checked : CheckedFunction) (targets : Std.HashSet String) :
    Std.HashMap String (List (String × Ty)) := Id.run do
  let .function fn := checked.decl.value | return {}
  let .statements body := fn.body | return {}
  let ix : Index := {fn := .null, checked, heads := {}, plan := none, types := {}, targets}
  return (indexFunction ix fn body).callScopes.map fun _ env => env.toList.filterMap fun (name,b) =>
    b.type?.map (name,·)

/-- The source index uses the declarations before name qualification and the checked ownership plan.
    It exposes no independently mutable compiler object or generated cleanup-node identity. -/
def sites (unit : ParsedModule) (checked : CheckedModule) (plans : Ownership.Plans)
    (names : Std.HashMap String String) (entry : Option String) (sourceName : String)
    (focus? : Option (Nat × Nat) := none) : Json := Id.run do
  let mut functions := #[]
  let mut bindings := #[]
  let mut statements := #[]
  let byName := checkedIndex checked.functions
  for d in unit.declarations do
    let .function decl := d.value | continue
    let ref := Json.mkObj [("file",toJson sourceName),("ordinal",toJson functions.size),
                           ("name_span",headSpan d.name),("name",toJson d.name.text)]
    let body := match decl.body with | .statements stmts => some stmts | _ => none
    let reason := match decl.body with
      | .statements _ => none | .signature | .provider .. => some "declaration" | _ => some "generated-origin"
    functions := functions.push <| reason.elim ref (fun x => ref.setObjVal! "unavailable_reason" (toJson x))
    if let some selection := entry then if selection != d.name.text then continue
    let name := names.getD d.name.text d.name.text
    let some f := byName[name]? | continue
    let plan := plans[name]?
    let ix : Index := {fn := ref, checked := f, heads := unit.statementHeads, plan, types := checked.types, focus?}
    let state := indexFunction ix decl (body.getD #[])
    bindings := bindings ++ state.bindings
    statements := statements ++ state.statements
  return Json.mkObj [("functions",toJson functions),("bindings",toJson bindings),("statements",toJson statements)]

end Vive.Surface.Authoring
