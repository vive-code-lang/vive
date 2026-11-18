-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model

namespace Vive.Surface.Ownership.ProductBodies

private abbrev Locals := Std.HashMap String Ty

private structure Header where
  params : Array (Option Ty)
  result : Option Ty
  authored : Bool
  deriving Inhabited

private structure Context where
  model : Model
  headers : Std.HashMap String Header
  path : String
  result : Option Ty
  forwarder : Bool

private def product (m : Model) (ty : Ty) := m.products.contains ty.spelling

private def carrier (m : Model) : Ty → Bool
  | .result ok _ => product m ok
  | _ => false

private def wrapped (m : Model) (ty : Ty) := product m ty || carrier m ty

private def blame (c : Context) (s : Site) (message : String) (code := "S_RESOURCE") : Except String α :=
  failAt c.path s code message

/-- Only explicit product operations and declared calls can introduce a tracked type here.
    General expression inference remains the elaborator's job. -/
private def resultOf (c : Context) (locals : Locals) : Expr → Option Ty
  | .name n => locals[n.text]?
  | .call n _ => (c.headers[n.text]?.bind (·.result)) <|> c.model.construct n.text
  | .propagate _ e => do
    let .result ok _ ← resultOf c locals e | none
    return ok
  | _ => none

private partial def arguments (c : Context) : Expr → Except String Unit
  | .call n args => do
    if let some h := c.headers[n.text]? then
      for ty in h.params, arg in args do
        if ty.any (wrapped c.model) && !(arg matches .name _) then
          blame c arg.site "an owning argument must name its available binding"
    if c.model.products.contains n.text then
      if let some arg := args[0]? then
        unless arg matches .name _ do blame c arg.site "wrapper construction requires a named owner"
    args.forM (arguments c)
  | .matchValue _ value arms => do
    arguments c value
    for (_,_,_,arm) in arms do arguments c arm
  | .unary _ e | .field e _ | .propagate _ e | .awaitTask _ e => arguments c e
  | .binary _ a b | .index a _ b => do arguments c a; arguments c b
  | .window e _ lo hi => do arguments c e; arguments c lo; arguments c hi
  | _ => pure ()

private def returnForm (c : Context) (locals : Locals) (e : Expr) : Except String Unit := do
  let some ty := c.result | return
  if product c.model ty then
    match e with
    | .name _ => pure ()
    | .call n _ =>
      unless c.headers[n.text]?.any (·.authored) do
        blame c e.site "wrapper return requires a named local or private helper call"
    | _ => blame c e.site "wrapper return requires a named local or private helper call"
  if carrier c.model ty then
    if c.forwarder then
      unless e matches .name _ do blame c e.site "carrier forwarder requires an exact named return"
    else
      let .call t args := e | blame c e.site "owning result requires Ok(name) or Err(scalar)"
      match t.tagName, args[0]? with
      | "Ok", some arg => unless arg matches .name _ do blame c arg.site "owning Ok requires a named wrapper"
      | "Err", some arg =>
        if (resultOf c locals arg).any (wrapped c.model) then blame c arg.site "an owning value cannot be copied into an error"
      | _, _ => pure () -- The outcome typer diagnoses malformed tags and arity.

private def bindNames (locals : Locals) (names : Array Token) (types : Array Ty) : Locals := Id.run do
  let mut next := locals
  for n in names, t in types do if n.text != "_" then next := next.insert n.text t
  return next

private partial def block (c : Context) (incoming : Locals) (loop : Bool) (stmts : Array Stmt) : Except String Unit := do
  let mut locals := incoming
  for st in stmts do
    match st with
    | .bind n ann e =>
      let ty := resultOf c locals e
      if let .name _ := e then
        if ty.any (wrapped c.model) then
          if ann.isSome && ty.any (carrier c.model) then blame c n.toSite "annotated owning results require a fresh factory call" "S_UNSUPPORTED"
          blame c e.site "an owning value cannot be copied"
      if let .propagate t arg := e then
        if loop && (resultOf c locals arg).any (carrier c.model) then
          blame c t.toSite "owning propagation requires a fresh binding outside loops" "S_SCOPE"
      arguments c e
      let value := ty <|> ann.map (fun t => c.model.types.annotation t.text)
      locals := value.elim (locals.erase n.text) (locals.insert n.text)
    | .assign n e =>
      if (resultOf c locals e).any (wrapped c.model) || locals[n.text]?.any (wrapped c.model) then
        blame c n.toSite "an owning value requires a fresh local binding"
      arguments c e
    | .usingOwner tok .. => blame c tok.toSite "owned products and failure scopes require a separate profile" "S_SCOPE"
    | .ret _ (some e) => returnForm c locals e; arguments c e
    | .branch cond yes no => arguments c cond; block c locals loop yes; block c locals loop no
    | .loop cond body => arguments c cond; block c locals true body
    | .count index bound body => arguments c bound; block c (locals.erase index.text) true body
    | .matchValue t e arms =>
      let ty := resultOf c locals e
      if loop && ty.any (carrier c.model) then
        blame c t.toSite "owning result matching inside loops requires a separate profile" "S_SCOPE"
      arguments c e
      for (tag,names,body) in arms do
        let fields := ty.bind fun kind => (c.model.types.alternatives kind).find? (·.1 == tag.tagName)
        let payload := fields.map (·.2) |>.getD #[]
        for n in names, f in payload do
          if n.text == "_" && product c.model f then blame c n.toSite "an owning payload cannot be discarded"
        block c (bindNames locals names payload) loop body
    | .unpack _ ns e =>
      let fields := (resultOf c locals e).map (fun t => (c.model.fields t).map (·.2)) |>.getD #[]
      locals := bindNames locals ns fields
    | .patternBind tag names e failure =>
      arguments c e
      block c locals loop failure
      let fields := (resultOf c locals e).bind fun t => (c.model.types.alternatives t).find? (·.1 == tag.tagName)
      locals := bindNames locals names (fields.map (·.2) |>.getD #[])
    | .assignField _ _ e | .capture _ e => arguments c e
    | .store _ i e => arguments c i; arguments c e
    | .taskScope _ body => block c locals loop body
    | _ => pure ()

/-- Check the selected private product and carrier source forms before a generic
    type error can obscure a forbidden copy, return or destructive match. -/
def admit (types : TypeEnv) (units : Array (String × ParsedModule)) : Except String Unit := do
  let model := Model.infer types
  if model.products.isEmpty then return
  let mut headers := {}
  for (_,m) in units do
    for decl in m.declarations do
      if let .function f := decl.value then
        let h : Header := ⟨f.params.map (fun p => p.type.map types.resolve), f.result.map types.resolve,
          (f.body matches .statements _) && !decl.isPublic⟩
        headers := headers.insert decl.name.text h
  for (path,m) in units do
    for decl in m.declarations do
      let .function f := decl.value | continue
      let .statements stmts := f.body | continue
      let h := headers.get! decl.name.text
      let locals := Std.HashMap.ofList <| (f.params.zip h.params).toList.filterMap fun (p,ty) =>
        ty.map (fun t => (p.name.text,t))
      block ⟨model,headers,path,h.result,h.params.any (·.any (carrier model))⟩ locals false stmts

end Vive.Surface.Ownership.ProductBodies
