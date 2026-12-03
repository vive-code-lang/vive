-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Scope
import Vive.Surface.Types

namespace Vive.Surface.Concurrency

/-- Only carrier words are copied into a task frame. Named records and cases
    keep their declared shape; types with a loan, owner or host leaf cannot
    acquire copy semantics by being wrapped in a record. -/
partial def copyable (types : TypeEnv) (ty : Ty) : Bool :=
  !types.ownerTypes.contains ty.spelling && (types.isScalar ty ||
    (types.isRecord ty && !(types.fields ty).isEmpty &&
      (types.fields ty).all fun field => copyable types field.2) ||
    (types.isOutcome ty &&
      (types.alternatives ty).all fun ctor => ctor.2.all (copyable types)))

private def readonly : Ty → Bool
  | .view .bytes | .view .words => true
  | _ => false

def parentResult (types : TypeEnv) : Ty → Bool
  | .result ok err => copyable types ok && (types.domain err).any fun d => d.lower == 0 && d.upper == 0
  | _ => false

def functionDecl (fn : CheckedFunction) : FunctionDecl :=
  match fn.decl.value with | .function d => d | _ => default

private def incoming (fn : CheckedFunction) (token : Token) : Bool :=
  let decl := functionDecl fn
  let origin := (fn.origins[token.toSite.key]?).map (·.toSite.key)
  decl.params.any fun p => p.mode == .view && origin == some p.name.toSite.key

def origin (fn : CheckedFunction) (token : Token) : Option (Prod Nat Nat) :=
  (fn.origins[token.toSite.key]?).map (·.toSite.key)

def incomingEdit (fn : CheckedFunction) (token : Token) : Bool :=
  ((functionDecl fn).params.zip fn.params).any fun (p,(_,ty)) =>
    p.mode == .edit && ty == .view .mutableBytes && origin fn token == some p.name.toSite.key

/-- An original extent binding is not a current-value proof after assignment.
    Reject writes and shadowing anywhere in the setup, including nested paths. -/
def changesExtent (fn : CheckedFunction) (witness : Token) (body : Array Stmt) : Bool :=
  let same := fun t => origin fn t == some witness.toSite.key
  let shadows := fun (t : Token) => t.text == witness.text && t.toSite.key != witness.toSite.key
  body.attach.any fun ⟨stmt,_mem⟩ => match stmt with
    | .assign t _ | .assignField t .. | .store t .. => same t
    | .bind t .. | .capture t _ | .usingOwner _ t _ => shadows t
    | .unpack _ names _ => names.any shadows
    | .branch _ a b => changesExtent fn witness a || changesExtent fn witness b
    | .loop _ b | .taskScope _ b => changesExtent fn witness b
    | .count t _ b => shadows t || changesExtent fn witness b
    | .patternBind _ names _ b => names.any shadows || changesExtent fn witness b
    | .matchValue _ _ arms => arms.attach.any fun ⟨(_,names,b),_arm⟩ => names.any shadows || changesExtent fn witness b
    | _ => false
termination_by sizeOf body
decreasing_by
  all_goals simp_wf
  all_goals have sm := Array.sizeOf_lt_of_mem _mem
  all_goals simp at sm
  all_goals first | omega | have sub := Array.sizeOf_lt_of_mem _arm; simp at sub; omega

private def badPartition (fn : CheckedFunction) (site : Site) : Except String Unit :=
  failAt fn.path site "S_UNSUPPORTED"
    "mutable tasks require complementary windows of one incoming edit Bytes root and an unchanged canonical extent"

def adjacent (fn : CheckedFunction) (first root stop start : Token) : Except String Unit := do
  unless origin fn root == origin fn first do badPartition fn root.toSite
  unless (origin fn stop).isSome && origin fn stop == origin fn start do badPartition fn start.toSite

def checkExtent (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt) (p : Partition) : Except String Unit := do
  let some extentOrigin := origin fn p.extent | badPartition fn p.extent.toSite
  let some witness := setup.findSome? (fun stmt => match stmt with
    | .bind t _ e => if t.toSite.key == extentOrigin then some (t,e) else none
    | _ => none) | badPartition fn p.extent.toSite
  let .call convert args := witness.2 | badPartition fn witness.1.toSite
  let some (.field (.name root) field) := single? args | badPartition fn witness.1.toSite
  unless field.text == "len" && incomingEdit fn root && origin fn root == origin fn p.root do
    badPartition fn root.toSite
  let some (.convert ty) := (fn.exprs[convert.toSite.key]?).bind (·.call) | badPartition fn convert.toSite
  unless (types.domain ty).isSome && !changesExtent fn witness.1 setup do badPartition fn witness.1.toSite

def checkParent (types : TypeEnv) (fn : CheckedFunction) (site : Site) : Except String Unit := do
  let mut roots := 0
  for (param,(_,ty)) in (functionDecl fn).params.zip fn.params do
    if param.mode == .edit && ty == .view .mutableBytes then roots := roots+1
    else unless param.mode == .value && copyable types ty do badPartition fn param.name.toSite
  unless roots == 1 do badPartition fn site

def partition (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt) (p : Partition) : Except String Unit := do
  unless incomingEdit fn p.root do badPartition fn p.root.toSite
  for (root,stop,start) in p.cuts do adjacent fn p.root root stop start
  checkExtent types fn setup p
  checkParent types fn p.root.toSite

def typeAt (fn : CheckedFunction) (e : Expr) : Except String Ty := do
  let some info := fn.exprs[e.site.key]? |
    failAt fn.path e.site "S_TYPE" "missing checked type for task operand"
  return info.type

def sourceTarget (fn : CheckedFunction) (e : Expr) : Except String String := do
  let some (.procedure name) := (fn.exprs[e.site.key]?).bind (·.call) |
    failAt fn.path e.site "S_UNSUPPORTED" "a task worker must be an ordinary Source function"
  return name

private def captureRoot (fn : CheckedFunction) (value : Expr) : Except String Token := do
  let .name token := value |
    failAt fn.path value.site "S_UNSUPPORTED" "a task view must name an incoming readonly root"
  unless incoming fn token do
    failAt fn.path token.toSite "S_UNSUPPORTED" "a task view must be the incoming readonly formal"
  return token

private def captures (types : TypeEnv) (fn : CheckedFunction) (expr : Expr) : Except String (Array (Prod Ty Token)) := do
  let .call _ args := expr | failAt fn.path expr.site "S_UNSUPPORTED" "expected a Source worker call"
  unless copyable types (← typeAt fn expr) do
    failAt fn.path expr.site "S_UNSUPPORTED" "worker return requires a closed copyable value"
  let mut views := #[]
  for arg in args do
    let ty ← typeAt fn arg
    if readonly ty then
      let root <- captureRoot fn arg
      views := views.push (ty, root)
    else unless copyable types ty do
      failAt fn.path arg.site "S_UNSUPPORTED" "worker capture is neither copyable nor an incoming readonly view"
  return views

def partitionCaptures (types : TypeEnv) (fn : CheckedFunction) (expr : Expr) : Except String Unit := do
  let .call _ args := expr | failAt fn.path expr.site "S_UNSUPPORTED" "expected a Source worker call"
  unless copyable types (<- typeAt fn expr) do
    failAt fn.path expr.site "S_UNSUPPORTED" "worker return requires a closed copyable value"
  for arg in args do
    if arg matches .window .. then
      unless (<- typeAt fn arg) == .view .mutableBytes do
        failAt fn.path arg.site "S_VIEW" "partitioned workers require edit Bytes windows"
    else unless copyable types (<- typeAt fn arg) do
      failAt fn.path arg.site "S_UNSUPPORTED" "partitioned workers cannot mix mutable and readonly captures"

private inductive Access where
  | readonly | extent | editable
  deriving BEq

def checkedStatements (fn : CheckedFunction) : Option (Array Stmt) :=
  match (functionDecl fn).body with | .statements body => some body | _ => none

/-- Classify executable expressions from typing facts. A host field and a
    scalar record field have identical syntax but different authority. -/
private partial def pureExpr (types : TypeEnv) (fn : CheckedFunction) (e : Expr) (access := Access.readonly) : Except String Unit := do
  let bad := fun (site : Site) => failAt (α := Unit) fn.path site "S_UNSUPPORTED" "task control requires closed copyable values or an incoming readonly view"
  match e with
  | .literal .. | .boolean .. => pure ()
  | .name t =>
    let ty ← typeAt fn e
    unless copyable types ty || (readonly ty && incoming fn t) ||
        (access == .editable && incomingEdit fn t) do bad e.site
  | .call _ args => for a in args do pureExpr types fn a access
  | .unary _ a | .propagate _ a => pureExpr types fn a access
  | .binary _ l r => pureExpr types fn l access; pureExpr types fn r access
  | .field base f =>
    let ty ← typeAt fn base
    if f.text == "len" && access != .readonly then
      if let .name t := base then
        if incomingEdit fn t then return
    if readonly ty && f.text == "len" then discard <| captureRoot fn base
    else unless types.isRecord ty && copyable types ty do bad f.toSite
    pureExpr types fn base access
  | .index base _ index =>
    if access == .editable && (match base with | .name t => incomingEdit fn t | _ => false) then
      pureExpr types fn index access
    else
      unless readonly (<- typeAt fn base) do bad e.site
      discard <| captureRoot fn base
      pureExpr types fn index access
  | .awaitTask .. => pure ()
  | .matchValue _ scrutinee arms =>
    pureExpr types fn scrutinee access
    for (_,_,_,expr) in arms do pureExpr types fn expr access
  | .window .. | .spawn .. => bad e.site

private partial def pureBlock (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) (access := Access.readonly) : Except String Unit := do
  for stmt in body do
    match stmt with
    | .bind _ _ e | .assign _ e | .unpack _ _ e | .assignField _ _ e => pureExpr types fn e access
    | .ret _ e => for a in e do pureExpr types fn a access
    | .branch test yes no =>
      pureExpr types fn test access
      pureBlock types fn yes access
      pureBlock types fn no access
    | .loop test next | .count _ test next | .patternBind _ _ test next =>
      pureExpr types fn test access
      pureBlock types fn next access
    | .store root index value =>
      unless access == .editable do
        failAt fn.path stmt.site "S_UNSUPPORTED" "task control cannot reach mutable or owning operations"
      unless incomingEdit fn root do
        failAt fn.path root.toSite "S_UNSUPPORTED" "a mutable task may store only through its incoming edit Bytes formal"
      pureExpr types fn index access
      pureExpr types fn value access
    | .transfer _ | .taskScope .. => pure ()
    | .matchValue _ value arms =>
      pureExpr types fn value access
      for arm in arms do pureBlock types fn arm.2.2 access
    | _ => failAt fn.path stmt.site "S_UNSUPPORTED" "task control cannot reach mutable or owning operations"

/-- Locate all scopes in the ordinary statement tree, including
    scopes in the continuation of another launch. -/
def scopes : Stmt → Array (Token × Array Stmt)
  | .taskScope group body => #[(group,body)] ++ body.attach.flatMap (fun ⟨st,_mem⟩ => scopes st)
  | .branch _ yes no =>
    yes.attach.flatMap (fun ⟨st,_mem⟩ => scopes st) ++ no.attach.flatMap (fun ⟨st,_mem⟩ => scopes st)
  | .loop _ b | .count _ _ b | .patternBind _ _ _ b => b.attach.flatMap fun ⟨st,_mem⟩ => scopes st
  | .matchValue _ _ arms => arms.attach.flatMap fun ⟨(_,_,b),_arm⟩ => b.attach.flatMap fun ⟨st,_mem⟩ => scopes st
  | _ => #[]
termination_by st => sizeOf st
decreasing_by
  all_goals simp_wf
  all_goals have sm := Array.sizeOf_lt_of_mem _mem
  all_goals first | omega | have sub := Array.sizeOf_lt_of_mem _arm; simp at sub; omega

private def checkViews (types : TypeEnv) (fn : CheckedFunction) (group : Token)
    (workers : Array Worker) : Except String Unit := do
  let capturesByWorker ← workers.mapM fun w => captures types fn w.call
  let views := capturesByWorker.flatten
  let some (ty, root) := views[0]? | return
  let mismatch := views.find? fun (kind, token) => kind != ty || origin fn token != origin fn root
  if ty == .view .words && views.all (fun (kind, _) => kind == ty) then
    unless capturesByWorker.all (·.size == 1) && mismatch.isNone do
      failAt fn.path group.toSite "S_UNSUPPORTED" "word readers require the same incoming Words root in every worker"
  else if let some (_, conflict) := mismatch then
    failAt fn.path conflict.toSite "S_UNSUPPORTED" "task workers require one exact incoming readonly root"

/-- Check the captures and continuation of a single lexical scope.
    The caller uses the result to track the first mutable dispatch. -/
def checkScope (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) (before : Nat)
    (group : Token) (statements : Array Stmt) : Except String Bool := do
  let parsed ← scope fn.path group statements
  for worker in parsed.workers do discard <| sourceTarget fn worker.call
  if let some p := partition? parsed then
    partition types fn (body.extract 0 before) p
    for worker in parsed.workers do partitionCaptures types fn worker.call
    pureBlock types fn parsed.tail .editable
    return true
  checkViews types fn group parsed.workers
  pureBlock types fn parsed.tail
  return false

/-- Report the first scope site and the first enclosing statement
    that dispatches mutable windows. Both guide the capture checks. -/
def scanScopes (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) :
    Except String (Option Site × Option Nat) := do
  let mut first := none
  let mut firstEdit := none
  for (st,i) in body.zipIdx do
    for (group,statements) in scopes st do
      first := first <|> some group.toSite
      -- In a branch or loop, the enclosing statement can also write
      -- the extent before this launch or before the next iteration.
      let before := if st.site.key == group.toSite.key then i else i+1
      if ← checkScope types fn body before group statements then
        firstEdit := firstEdit <|> some i
  return (first,firstEdit)

abbrev TaskCall := String × Site × String × Bool

/-- A function with a lexical launch contributes its calls to the
    worker worklist, with the source site and its access mode. -/
def taskRoots (m : CheckedModule) : Except String (Array TaskCall) := do
  let mut todo : Array TaskCall := #[]
  for fn in m.functions do
    unless fn.effects.contains "spawn" do continue
    let some body := checkedStatements fn | continue
    let (first,firstEdit) ← scanScopes m.types fn body
    let some site := first | continue
    if let some i := firstEdit then
      pureBlock m.types fn (body.extract 0 (i+1)) .extent
      pureBlock m.types fn (body.extract (i+1) body.size) .editable
    else pureBlock m.types fn body
    for name in fn.calls do todo := todo.push (name,site,fn.path,firstEdit.isSome)
  return todo

/-- Start the worker closure in the order and modes selected by scope admission. -/
def checkWorkers (m : CheckedModule) (roots : Array TaskCall) : Except String Unit := do
  if roots.isEmpty then return
  let index := m.functions.foldl (fun (map : Std.HashMap String CheckedFunction) f => map.insert f.decl.name.text f) {}
  let mut todo := roots
  let mut seen : Std.HashSet (String × Bool) := {}
  let mut i := 0
  while h : i < todo.size do
    let (name,site,path,mutable) := todo[i]
    i := i+1
    if seen.contains (name,mutable) then continue
    seen := seen.insert (name,mutable)
    let some fn := index[name]? | failAt path site "S_UNSUPPORTED" s!"task worker '{name}' requires a closed Source body"
    let some body := checkedStatements fn | failAt path site "S_UNSUPPORTED" s!"task worker '{name}' requires a closed Source body"
    unless fn.effects.isEmpty && copyable m.types fn.result do
      failAt fn.path fn.decl.name.toSite "S_UNSUPPORTED" "task worker must be effect-free with a copyable result"
    let mut roots := 0
    for (param, (_,ty)) in (functionDecl fn).params.zip fn.params do
      if mutable && param.mode == .edit && ty == .view .mutableBytes then roots := roots+1
      else unless (param.mode == .value && copyable m.types ty) ||
          (!mutable && param.mode == .view && readonly ty) do
        failAt fn.path param.name.toSite "S_UNSUPPORTED" "unsupported task worker formal"
    if roots > 1 then
      failAt fn.path fn.decl.name.toSite "S_UNSUPPORTED" "a mutable task helper requires at most one edit Bytes root"
    pureBlock m.types fn body (if mutable then .editable else .readonly)
    for callee in fn.calls do todo := todo.push (callee,fn.decl.name.toSite,fn.path,mutable)

/-- Check the closed call graph of the parent and every dispatched worker.
    A provider cannot establish purity by omitting an effect annotation. -/
def validate (m : CheckedModule) : Except String Unit := do
  checkWorkers m (← taskRoots m)

end Vive.Surface.Concurrency
