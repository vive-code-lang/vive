-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Captures

namespace Vive.Surface.Concurrency

inductive Access where
  | readonly | extent | editable
  deriving DecidableEq

def editName (fn : CheckedFunction) : Expr → Bool
  | .name t => incomingEdit fn t
  | _ => false

def editLength (fn : CheckedFunction) (mode : Access) (base : Expr) (field : Token) :=
  field.text == "len" && mode != .readonly && editName fn base

/-- Classify executable expressions from typing facts. A host field and a
    scalar record field have identical syntax but different authority. -/
def pureExpr (types : TypeEnv) (fn : CheckedFunction) (e : Expr) (access := Access.readonly) : Except String Unit := do
  let bad := fun (site : Site) => failAt (α := Unit) fn.path site "S_UNSUPPORTED" "task control requires closed copyable values or an incoming readonly view"
  match e with
  | .literal .. | .boolean .. => pure ()
  | .name t =>
    let ty ← typeAt fn e
    unless copyable types ty || (readonly ty && incoming fn t) ||
        (access == .editable && incomingEdit fn t) do bad e.site
  | .call _ args => for _mem : a in args do pureExpr types fn a access
  | .unary _ a | .propagate _ a => pureExpr types fn a access
  | .binary _ l r => pureExpr types fn l access; pureExpr types fn r access
  | .field base f =>
    let ty ← typeAt fn base
    if editLength fn access base f then return
    if readonly ty && f.text == "len" then discard <| captureRoot fn base
    else unless types.isRecord ty && copyable types ty do bad f.toSite
    pureExpr types fn base access
  | .index base _ index =>
    unless access == .editable && editName fn base do
      unless readonly (<- typeAt fn base) do bad e.site
      discard <| captureRoot fn base
    pureExpr types fn index access
  | .awaitTask .. => pure ()
  | .matchValue _ scrutinee arms =>
    pureExpr types fn scrutinee access
    for _mem : (_,_,_,expr) in arms do pureExpr types fn expr access
  | .window .. | .spawn .. => bad e.site
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have sm := Array.sizeOf_lt_of_mem _mem; simp at sm; omega

mutual
  def pureBlock (types : TypeEnv) (fn : CheckedFunction) (body : Array Stmt) (access := Access.readonly) : Except String Unit := do
    for _mem : stmt in body do
      pureStmt types fn stmt access
  termination_by sizeOf body
  decreasing_by exact Array.sizeOf_lt_of_mem _mem

  def pureStmt (types : TypeEnv) (fn : CheckedFunction) (stmt : Stmt) (access := Access.readonly) : Except String Unit := do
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
      for _arm : (_,_,stmts) in arms do pureBlock types fn stmts access
    | _ => failAt fn.path stmt.site "S_UNSUPPORTED" "task control cannot reach mutable or owning operations"
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals first | omega | have sm := Array.sizeOf_lt_of_mem _arm; simp at sm; omega
end

end Vive.Surface.Concurrency
