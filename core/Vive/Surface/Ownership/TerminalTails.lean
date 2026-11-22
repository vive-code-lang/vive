-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Ownership.Model
import Vive.Surface.ModuleGraph

namespace Vive.Surface.Ownership.TerminalTails

private structure Rewrite where
  original : Array Site
  shared : Array Site
  loop : Site
  deriving Inhabited

private structure Changes where
  exprs : SiteMap ExprInfo
  rewrites : Array Rewrite := #[]
  deriving Inhabited

structure Plan where
  functions : Std.HashMap String CheckedFunction := {}
  origins : Array Lean.Json := #[]
  deriving Inhabited

def Plan.apply (p : Plan) (f : CheckedFunction) := p.functions.getD f.decl.name.text f

def Plan.report (p : Plan) (experimental : Bool) := Lean.Json.mkObj [
  ("experimental",Lean.toJson experimental),("rewrites",Lean.toJson p.origins.size),("origins",.arr p.origins)]

private structure Context where
  fn : CheckedFunction
  ownership : FunctionPlan
  model : Model

/-- Identities of resolved variables and calls are part of expression equality. -/
private partial def sameReturn (c : Context) (a b : Expr) : Bool := Id.run do
  let some x := c.fn.exprs[a.site.key]? | return false
  let some y := c.fn.exprs[b.site.key]? | return false
  if x.type != y.type || c.model.linear x.type then return false
  match a,b with
  | .name p,.name q =>
    let some u := c.fn.origins[p.toSite.key]? | return false
    return (c.fn.origins[q.toSite.key]?).any (fun v => u.toSite.key == v.toSite.key)
  | .literal _ p,.literal _ q => return p == q
  | .boolean _ p,.boolean _ q => return p == q
  | .unary op v,.unary op' w => return op.text == op'.text && sameReturn c v w
  | .binary op l r,.binary op' l' r' =>
    return op.text == op'.text && sameReturn c l l' && sameReturn c r r'
  | .call _ vs,.call _ ws =>
    return x.call.isSome && x.call == y.call && vs.size == ws.size &&
      (vs.zip ws).all fun (v,w) => sameReturn c v w
  | _,_ => return false

private structure Tail where
  close : Token
  owner : Token
  result : Expr
  sites : Array Site
  deriving Inhabited

private def tail? (c : Context) (xs : Array Stmt) : Option Tail := do
  guard (xs.size ≥ 2)
  let .bind bound _ (.propagate _ (.call close #[.name name])) := xs[xs.size-2]! | none
  let .ret at_ (some result) := xs.back! | none
  let owner ← c.fn.origins[name.toSite.key]?
  let duties ← c.ownership.entries[bound.toSite.key]?
  let duty ← duties.find? fun d => d.source.toSite.key == owner.toSite.key
  guard duty.policy.isSome
  guard (c.model.finalizers[duty.ty.spelling]? == some close.text)
  return ⟨close,owner,result,#[bound.toSite,at_]⟩

/-- These are exactly the expression shapes admitted by tail? and sameReturn. -/
private partial def discardExpr (sites : SiteMap ExprInfo) (e : Expr) : SiteMap ExprInfo :=
  let sites := sites.erase e.site.key
  match e with
  | .matchValue _ value arms => arms.foldl (fun s (_,_,_,arm) => discardExpr s arm) (discardExpr sites value)
  | .call _ args => args.foldl discardExpr sites
  | .binary _ l r => discardExpr (discardExpr sites l) r
  | .unary _ x | .propagate _ x => discardExpr sites x
  | _ => sites

/-- Walk only branches of this loop. A break inside a nested loop has a different target. -/
private partial def redirect (c : Context) (target : Tail) (loop : Site) (xs : Array Stmt) :
    StateM Changes (Array Stmt) := do
  let mut out ← xs.mapM fun st => do
    match st with
    | .branch e yes no => return .branch e (← redirect c target loop yes) (← redirect c target loop no)
    | .matchValue t e arms =>
      return .matchValue t e (← arms.mapM fun (tag,ns,b) => do return (tag,ns,← redirect c target loop b))
    | _ => return st
  if let some old := tail? c xs then
    if old.close.text == target.close.text && old.owner.toSite.key == target.owner.toSite.key &&
        sameReturn c old.result target.result then
      let .bind n _ e := xs[xs.size-2]! | return out
      modify fun s => {exprs := discardExpr (discardExpr s.exprs e) old.result,
                        rewrites := s.rewrites.push ⟨old.sites,target.sites,loop⟩}
      out := out.pop.pop.push (.transfer (n.toSite.token "break"))
  return out

private partial def share (c : Context) (xs : Array Stmt) : StateM Changes (Array Stmt) := do
  let mut out ← xs.mapM fun st => do
    match st with
    | .branch e yes no => return .branch e (← share c yes) (← share c no)
    | .loop e body => return .loop e (← share c body)
    | .count t e body => return .count t e (← share c body)
    | .matchValue t e arms =>
      return .matchValue t e (← arms.mapM fun (tag,ns,b) => do return (tag,ns,← share c b))
    | _ => return st
  if out.size ≥ 3 then
    let i := out.size-3
    if let .loop e body := out[i]! then
      if let some target := tail? c out then
        out := out.set! i (.loop e (← redirect c target e.site body))
  return out

private def position (s : Site) := Lean.Json.mkObj [("line",Lean.toJson s.line),("column",Lean.toJson s.column)]

private def origin (file : UnitSource) (ends : SiteMap Site) (r : Rewrite) : Lean.Json := Id.run do
  let name := Lean.toJson file.label
  let span := fun (s : Site) => Lean.Json.mkObj [
    ("source",name),("start",position s),("end",position (ends.get! s.key))]
  let head := file.parsed.statementHeads.get! r.loop.key
  return Lean.Json.mkObj [("original_tail",Lean.toJson (r.original.map span)),
    ("shared_tail",Lean.toJson (r.shared.map span)),("replacement","break"),
    ("loop",(position head.toSite).setObjVal! "source" name)]

/-- Build lowering bodies from admitted, typed statements. The authored tree remains available
    for tooling. Semicolon ends are read from tokens only when a tail was actually shared. -/
private def origins (file : UnitSource) (rewrites : Array Rewrite) : Except String (Array Lean.Json) := do
  let wanted := Std.HashSet.ofList <| rewrites.toList.flatMap fun r => (r.original ++ r.shared).toList.map Site.key
  let mut ends : SiteMap Site := {}
  let mut stop : Site := default
  for tok in (← lex file.label file.source 1).reverse do
    if tok.text == ";" then stop := {tok.toSite with column := tok.column+1}
    if wanted.contains tok.toSite.key then ends := ends.insert tok.toSite.key stop
  return rewrites.map (origin file ends)

def plan (checked : CheckedModule) (owners : Array Ownership.Plan) (files : Array UnitSource) : Except String Plan := do
  let plans := Std.HashMap.ofList <| (files.zip owners).toList.map fun (file,p) => (file.label,p)
  let mut functions := {}
  let mut changesByPath : Std.HashMap String (Array Rewrite) := {}
  for f in checked.functions do
    let .function decl := f.decl.value | continue
    let .statements body := decl.body | continue
    let some group := plans[f.path]? | continue
    let some owned := group.functions[f.decl.name.text]? | continue
    let (stmts,changes) := (share ⟨f,owned,group.model⟩ body).run {exprs := f.exprs}
    if changes.rewrites.isEmpty then continue
    let fn := {f with exprs := changes.exprs, decl := {f.decl with value := .function {decl with body := .statements stmts}}}
    functions := functions.insert f.decl.name.text fn
    changesByPath := changesByPath.alter f.path fun xs => some (xs.getD #[] ++ changes.rewrites)
  let mut locations := #[]
  for file in files do
    if let some changes := changesByPath[file.label]? then
      locations := locations ++ (← origins file changes)
  return {functions,origins := locations}

end Vive.Surface.Ownership.TerminalTails
