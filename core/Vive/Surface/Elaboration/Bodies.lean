-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import Vive.Source.Targets
import Vive.Surface.Elaboration.Headers
import Vive.Surface.Elaboration.Statements
import Vive.Surface.Elaboration.Constants

/-! Collect lexical observations for a body and resolve them from the solved store. -/

namespace Vive.Surface.Elaboration

structure Inferred where
  work : Work
  exprs : SiteMap (Var × Option CallTarget)
  bindings : SiteMap Var
  origins : SiteMap Token
  stored : Std.HashSet (Nat × Nat)
  synthetic : SiteMap Site
  calls : Array String
  task : Bool

/-- Collect the effects and constraints appropriate to this source form. -/
def Work.checkBody (w : Work) : Solve Unit := do
  match w.function.body with
  | .statements body =>
    unless ← statements body true do atSite w.decl.name.toSite "S_RETURN" "function can finish without returning a value"
  | .framed _ lines =>
    for ln in lines do
      for n in Source.Targets.names ln.words do
        modify fun q => {q with calls := q.calls.insert n}
  | .forwarding t _ =>
    unless (← get).signatures.contains t.text do atSite t.toSite "S_FORWARD" s!"unknown forwarding target {t.text}"
    modify fun q => {q with calls := q.calls.insert t.text}
  | _ => pure ()

/-- Start a fresh set of per-function observations while retaining the shared solver. -/
def Work.start (w : Work) (result : Ty) (q : Problem) : Problem :=
  {q with path := w.path, heads := w.heads, functionName := w.decl.name.text, result, task := false,
          locals := {}, scope := {}, inside := 0, exprs := {}, bindings := {}, origins := {},
          stored := {}, synthetic := {}, calls := {}}

def Work.snapshot (w : Work) (q : Problem) : Inferred :=
  ⟨w,q.exprs,q.bindings,q.origins,q.stored,q.synthetic,q.calls.toArray,q.task⟩

def Work.generate (w : Work) (f : Signature) (result : Ty) : Solve Inferred := do
  modify (w.start result)
  for (name,v,_) in f.params do bind name v false true
  w.checkBody
  return w.snapshot (←get)

def infer (w : Work) : Solve Inferred := do
  modify fun q => {q with path := w.path}
  let f := (← get).signatures.get! w.decl.name.text
  let result ← w.checkContract f
  w.generate f result

def Inferred.location (row : Inferred) (site : Nat × Nat) :=
  row.synthetic.getD site (Site.atPosition site.1 site.2)

/-- Resolve recorded cells in traversal order and report failures at their source sites. -/
@[inline] def Inferred.resolveMap (row : Inferred) (sites : SiteMap α) (slot : α → Var)
    (build : α → Ty → β) : Solve (SiteMap β) :=
  sites.foldM (fun values site item => do
    let ty ← known (row.location site) (slot item)
    return values.insert site (build item ty)) {}

def Inferred.resolveSites (row : Inferred) : Solve (SiteMap ExprInfo) :=
  row.resolveMap row.exprs Prod.fst (fun item ty => ⟨ty,none,item.2⟩)

def Inferred.resolveBindings (row : Inferred) : Solve (SiteMap Ty) :=
  row.resolveMap row.bindings id (fun _ ty => ty)

def resolveParameter (p : Token × Var × ParamMode) : Solve (String × Ty) := do
  let ty ← known p.1.toSite p.2.1 "unresolved private parameter contract; add an annotation"
  return (p.1.text,ty)

def finish (row : Inferred) : Solve CheckedFunction := do
  let w := row.work
  modify fun q => {q with path := w.path}
  let q ← get
  let sig := q.signatures.get! w.decl.name.text
  let exprs ← row.resolveSites
  let bindings ← row.resolveBindings
  let ps ← sig.params.mapM resolveParameter
  let body := match w.function.body with | .statements xs => xs | _ => #[]
  let folded ← liftM <| constants ⟨w.path,q.env,row.stored,exprs,q.binder?,q.needs⟩ body
  if q.binder?.isSome then modify fun st => {st with needs := folded.needs}
  return {path := w.path,decl := w.decl,params := ps,result := ← known w.decl.name.toSite sig.result,exprs := folded.exprs,bindings,origins := row.origins,
          calls := row.calls,effects := if row.task then #["spawn"] else #[]}

def Work.solveBody (w : Work) : Solve CheckedFunction := do
  let row ← infer w
  solveConstraints
  finish row

def BodyChecker.check (c : BodyChecker) (path : String) (header : Decl) (stmts : Array Stmt) : Except String CheckedFunction := do
  let .function f := header.value | unreachable!
  let f := {f with body := .statements stmts}
  let w : Work := ⟨path,{header with value := .function f},f,{}⟩
  return (← Pass.finish w.solveBody c.problem).1

end Vive.Surface.Elaboration
