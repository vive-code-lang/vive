-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Scope
import Vive.Surface.Types

namespace Vive.Surface.Concurrency

/-- Only carrier words are copied into a task frame. Named records and cases
    keep their declared shape; types with a loan, owner or host leaf cannot
    acquire copy semantics by being wrapped in a record. -/
private partial def copyable (types : TypeEnv) (ty : Ty) : Bool :=
  !types.ownerTypes.contains ty.spelling && (types.isScalar ty ||
    (types.isRecord ty && !(types.fields ty).isEmpty &&
      (types.fields ty).all fun field => copyable types field.2) ||
    (types.isOutcome ty &&
      (types.alternatives ty).all fun ctor => ctor.2.all (copyable types)))

private def readonly : Ty → Bool
  | .view .bytes | .view .words => true
  | _ => false

def parentResult (types : TypeEnv) : Ty → Bool
  | .result ok err => types.isScalar ok && (types.domain err).any fun d => d.lower == 0 && d.upper == 0
  | _ => false

private def functionDecl (fn : CheckedFunction) : FunctionDecl :=
  match fn.decl.value with | .function d => d | _ => default

private def incoming (fn : CheckedFunction) (token : Token) : Bool :=
  let decl := functionDecl fn
  let origin := (fn.origins[token.toSite.key]?).map (·.toSite.key)
  decl.params.any fun p => p.mode == .view && origin == some p.name.toSite.key

private def typeAt (fn : CheckedFunction) (e : Expr) : Except String Ty := do
  let some info := fn.exprs[e.site.key]? |
    failAt fn.path e.site "S_TYPE" "missing checked type for task operand"
  return info.type

private def sourceTarget (fn : CheckedFunction) (e : Expr) : Except String String := do
  let some (.procedure name) := (fn.exprs[e.site.key]?).bind (·.call) |
    failAt fn.path e.site "S_UNSUPPORTED" "a task worker must be an ordinary Source function"
  return name

private def captureRoot (fn : CheckedFunction) (value : Expr) : Except String String := do
  let .name token := value |
    failAt fn.path value.site "S_UNSUPPORTED" "a task view must name an incoming readonly root"
  unless incoming fn token do
    failAt fn.path token.toSite "S_UNSUPPORTED" "a task view must be the incoming readonly formal"
  return token.text

private def captures (types : TypeEnv) (fn : CheckedFunction) (expr : Expr) : Except String (Array String) := do
  let .call _ args := expr | failAt fn.path expr.site "S_UNSUPPORTED" "expected a Source worker call"
  unless copyable types (← typeAt fn expr) do
    failAt fn.path expr.site "S_UNSUPPORTED" "worker return requires a closed copyable value"
  let mut spans := #[]
  for arg in args do
    let ty ← typeAt fn arg
    if readonly ty then
      let name ← captureRoot fn arg
      if ty == .view .words then spans := spans.push name
    else unless copyable types ty do
      failAt fn.path arg.site "S_UNSUPPORTED" "worker capture is neither copyable nor an incoming readonly view"
  return spans

private def checkedStatements (fn : CheckedFunction) : Option (Array Stmt) :=
  match (functionDecl fn).body with | .statements body => some body | _ => none

/-- Classify executable expressions from typing facts. A host field and a
    scalar record field have identical syntax but different authority. -/
private partial def pureExpr (types : TypeEnv) (fn : CheckedFunction) (e : Expr) : Except String Unit := do
  let bad := fun (site : Site) => failAt (α := Unit) fn.path site "S_UNSUPPORTED" "task control requires closed copyable values or an incoming readonly view"
  match e with
  | .literal .. | .boolean .. => pure ()
  | .name t =>
    let ty ← typeAt fn e
    unless copyable types ty || (readonly ty && incoming fn t) do bad e.site
  | .call _ args => for a in args do pureExpr types fn a
  | .unary _ a | .propagate _ a => pureExpr types fn a
  | .binary _ l r => pureExpr types fn l; pureExpr types fn r
  | .field base f =>
    let ty ← typeAt fn base
    if readonly ty && f.text == "len" then discard <| captureRoot fn base
    else unless types.isRecord ty && copyable types ty do bad f.toSite
    pureExpr types fn base
  | .index base _ index =>
    unless readonly (← typeAt fn base) do bad e.site
    discard <| captureRoot fn base
    pureExpr types fn index
  | .window .. | .spawn .. | .awaitTask .. | .matchValue .. => bad e.site

private partial def pureBlock (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) : Except String Unit := do
  for stmt in body do
    match stmt with
    | .bind _ _ e | .assign _ e | .unpack _ _ e | .assignField _ _ e => pureExpr types fn e
    | .ret _ e => for a in e do pureExpr types fn a
    | .branch test yes no =>
      pureExpr types fn test
      pureBlock types fn yes
      pureBlock types fn no
    | .loop test next | .count _ test next | .patternBind _ _ test next =>
      pureExpr types fn test
      pureBlock types fn next
    | .transfer _ => pure ()
    | .matchValue _ value arms =>
      pureExpr types fn value
      for arm in arms do pureBlock types fn arm.2.2
    | _ => failAt fn.path stmt.site "S_UNSUPPORTED" "task control cannot reach mutable, owning or nested task operations"

/-- Check the closed call graph of the parent setup, two workers and settled
    continuation. External providers never become pure merely by omitting an
    effect annotation. -/
def validate (m : CheckedModule) : Except String Unit := do
  unless m.functions.any (·.effects.contains "spawn") do return
  let index := m.functions.foldl (fun (map : Std.HashMap String CheckedFunction) f => map.insert f.decl.name.text f) {}
  let mut todo : Array (String × Site × String) := #[]
  for fn in m.functions do
    let some body := checkedStatements fn | continue
    for offset in [:body.size] do
      let .taskScope group statements := body[offset]! | continue
      unless offset+1 == body.size do failAt fn.path group.toSite "S_SCOPE" "task scope must end the function"
      unless parentResult m.types fn.result do
        failAt fn.path group.toSite "S_TYPE" "task scope requires a scalar result and a singleton-zero error"
      let parsed ← scope fn.path group statements
      let left ← captures m.types fn parsed.foreground
      let right ← captures m.types fn parsed.child
      if (!left.isEmpty || !right.isEmpty) && (left.size != 1 || left != right) then
        failAt fn.path group.toSite "S_UNSUPPORTED" "word readers require the same incoming Words root in both workers"
      discard <| sourceTarget fn parsed.foreground
      discard <| sourceTarget fn parsed.child
      pureBlock m.types fn (body.extract 0 offset)
      pureBlock m.types fn parsed.tail
      for name in fn.calls do todo := todo.push (name,group.toSite,fn.path)
  let mut seen : Std.HashSet String := {}
  let mut i := 0
  while h : i < todo.size do
    let (name,site,path) := todo[i]
    i := i+1
    if seen.contains name then continue
    seen := seen.insert name
    let some fn := index[name]? | failAt path site "S_UNSUPPORTED" s!"task worker '{name}' requires a closed Source body"
    let some body := checkedStatements fn | failAt path site "S_UNSUPPORTED" s!"task worker '{name}' requires a closed Source body"
    unless fn.effects.isEmpty && copyable m.types fn.result do
      failAt fn.path fn.decl.name.toSite "S_UNSUPPORTED" "task worker must be effect-free with a copyable result"
    for (param, (_,ty)) in (functionDecl fn).params.zip fn.params do
      unless (param.mode == .value && copyable m.types ty) || (param.mode == .view && readonly ty) do
        failAt fn.path param.name.toSite "S_UNSUPPORTED" "unsupported task worker formal"
    pureBlock m.types fn body
    for callee in fn.calls do todo := todo.push (callee,fn.decl.name.toSite,fn.path)

end Vive.Surface.Concurrency
