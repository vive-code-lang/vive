-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Purity
import Vive.Surface.Concurrency.Workers

namespace Vive.Surface.Concurrency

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

/-- The conversion is recorded at the explicit call or at the contextual read. -/
def extentInput? : Expr → Option Expr
  | .call _ args => single? args
  | e => some e

def checkExtent (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt) (p : Partition) : Except String Unit := do
  let some extentOrigin := origin fn p.extent | badPartition fn p.extent.toSite
  let some witness := setup.findSome? (fun stmt => match stmt with
    | .bind t _ e => if t.toSite.key == extentOrigin then some (t,e) else none
    | _ => none) | badPartition fn p.extent.toSite
  let some (.field (.name root) field) := extentInput? witness.2 | badPartition fn witness.1.toSite
  unless field.text == "len" && incomingEdit fn root && origin fn root == origin fn p.root do
    badPartition fn root.toSite
  let site : Site := witness.2.site
  let some ty := (fn.exprs[site.key]?).bind ExprInfo.conversion? | badPartition fn site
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

def sourceTarget (fn : CheckedFunction) (e : Expr) : Except String String := do
  let some (.procedure name) := (fn.exprs[e.site.key]?).bind (·.call) |
    failAt fn.path e.site "S_UNSUPPORTED" "a task worker must be an ordinary Source function"
  return name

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

def checkedStatements (fn : CheckedFunction) : Option (Array Stmt) :=
  match (functionDecl fn).body with | .statements body => some body | _ => none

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

def workerParameter (types : TypeEnv) (path : String) (edit : Bool) (count : Nat)
    (pair : ParamDecl × (String × Ty)) : Except String Nat := do
  let (p,_,ty) := pair
  if edit && p.mode == .edit && ty == .view .mutableBytes then return count+1
  unless (p.mode == .value && copyable types ty) || (!edit && p.mode == .view && readonly ty) do
    failAt path p.name.toSite "S_UNSUPPORTED" "unsupported task worker formal"
  return count

def checkWorker (types : TypeEnv) (call : TaskCall) (fn : CheckedFunction) : Except String Unit := do
  let edit := (WorkerGraph.key call).2
  let some body := checkedStatements fn | WorkerGraph.missing call
  unless fn.effects.isEmpty && copyable types fn.result do
    failAt fn.path fn.decl.name.toSite "S_UNSUPPORTED" "task worker must be effect-free with a copyable result"
  let count ← ((functionDecl fn).params.zip fn.params).foldlM (workerParameter types fn.path edit) 0
  if count > 1 then
    failAt fn.path fn.decl.name.toSite "S_UNSUPPORTED" "a mutable task helper requires at most one edit Bytes root"
  pureBlock types fn body (if edit then .editable else .readonly)

/-- Start the worker closure in the order and modes selected by scope admission. -/
def checkWorkers (m : CheckedModule) (roots : Array TaskCall) : Except String Unit := do
  if roots.isEmpty then return
  discard <| WorkerGraph.walk (WorkerGraph.index m) (checkWorker m.types) roots 0 {}

/-- Check the closed call graph of the parent and every dispatched worker.
    A provider cannot establish purity by omitting an effect annotation. -/
def validate (m : CheckedModule) : Except String Unit := do
  checkWorkers m (← taskRoots m)

end Vive.Surface.Concurrency
