-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Payload
import Vive.Surface.Concurrency.Scope

namespace Vive.Surface.Concurrency

def functionDecl (fn : CheckedFunction) : FunctionDecl :=
  match fn.decl.value with | .function d => d | _ => default

def origin (fn : CheckedFunction) (token : Token) : Option (Prod Nat Nat) :=
  (fn.origins[token.toSite.key]?).map (·.toSite.key)

def incoming (fn : CheckedFunction) (token : Token) : Bool :=
  let root := origin fn token
  (functionDecl fn).params.any fun p => p.mode == .view && root == some p.name.toSite.key

def incomingEdit (fn : CheckedFunction) (token : Token) : Bool :=
  ((functionDecl fn).params.zip fn.params).any fun (p,(_,ty)) =>
    p.mode == .edit && ty == .view .mutableBytes && origin fn token == some p.name.toSite.key

def typeAt (fn : CheckedFunction) (e : Expr) : Except String Ty := do
  let some info := fn.exprs[e.site.key]? |
    failAt fn.path e.site "S_TYPE" "missing checked type for task operand"
  return info.type

def captureRoot (fn : CheckedFunction) (value : Expr) : Except String Token := do
  let .name token := value |
    failAt fn.path value.site "S_UNSUPPORTED" "a task view must name an incoming readonly root"
  unless incoming fn token do
    failAt fn.path token.toSite "S_UNSUPPORTED" "a task view must be the incoming readonly formal"
  return token

abbrev ViewUse := Ty × Token

/-- Only readonly views contribute an incoming root to the scope. -/
def capture (types : TypeEnv) (fn : CheckedFunction) (views : Array ViewUse) (arg : Expr) :
    Except String (Array ViewUse) := do
  let ty ← typeAt fn arg
  if readonly ty then
    let root ← captureRoot fn arg
    return views.push (ty,root)
  unless copyable types ty do
    failAt fn.path arg.site "S_UNSUPPORTED" "worker capture is neither copyable nor an incoming readonly view"
  return views

def captures (types : TypeEnv) (fn : CheckedFunction) (expr : Expr) : Except String (Array ViewUse) := do
  let .call _ args := expr | failAt fn.path expr.site "S_UNSUPPORTED" "expected a Source worker call"
  unless copyable types (← typeAt fn expr) do
    failAt fn.path expr.site "S_UNSUPPORTED" "worker return requires a closed copyable value"
  args.foldlM (capture types fn) #[]

/-- All views share one original binding. Each word reader takes exactly
    one capture of that root. -/
def sharing (fn : CheckedFunction) (group : Token) (capturesByWorker : Array (Array ViewUse)) :
    Except String Unit := do
  let views := capturesByWorker.flatten
  let some (ty, root) := views[0]? | return
  let mismatch := views.find? fun (kind, token) => kind != ty || origin fn token != origin fn root
  if ty == .view .words && views.all (fun (kind, _) => kind == ty) then
    unless capturesByWorker.all (·.size == 1) && mismatch.isNone do
      failAt fn.path group.toSite "S_UNSUPPORTED" "word readers require the same incoming Words root in every worker"
  else if let some (_, conflict) := mismatch then
    failAt fn.path conflict.toSite "S_UNSUPPORTED" "task workers require one exact incoming readonly root"

def checkViews (types : TypeEnv) (fn : CheckedFunction) (group : Token)
    (workers : Array Worker) : Except String Unit := do
  let capturesByWorker ← workers.mapM fun w => captures types fn w.call
  sharing fn group capturesByWorker

end Vive.Surface.Concurrency
