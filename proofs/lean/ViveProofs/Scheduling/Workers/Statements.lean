-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Expressions
import ViveProofs.Effects.Generation.Statements

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Scope.Windows (ParentRoot)
open Effects.Generation (subblocks)

/-- Substatements of a branch, loop, pattern binding or match.
    A nested task scope has its own launch and continuation checks. -/
def nested (st : Stmt) := (subblocks st).flatten

def values : Stmt → Array Expr
  | .bind _ _ e | .assign _ e | .unpack _ _ e | .assignField _ _ e
  | .loop e _ | .count _ e _ | .patternBind _ _ e _ | .branch e .. | .matchValue _ e _ => #[e]
  | .ret _ e => e.toArray
  | .store _ index value => #[index,value]
  | _ => #[]

def Action (fn : CheckedFunction) (mode : Access) : Stmt → Prop
  | .store root .. => mode = .editable ∧ ParentRoot fn root
  | .usingOwner .. | .capture .. => False
  | _ => True

def Allows (env : TypeEnv) (fn : CheckedFunction) (mode : Access) (st : Stmt) :=
  Action fn mode st ∧ ∀ e ∈ values st, Readable env fn mode e

def Statement (env : TypeEnv) (fn : CheckedFunction) (mode : Access) := Tree.Every nested (Allows env fn mode)

def Body (env : TypeEnv) (fn : CheckedFunction) (mode : Access) (body : Array Stmt) :=
  ∀ st ∈ body, Statement env fn mode st

private theorem nested_smaller (st child) (h : child ∈ nested st) : sizeOf child < sizeOf st := by
  obtain ⟨b,sub,mem⟩ := Array.mem_flatten.mp h
  have sm := Array.sizeOf_lt_of_mem mem
  cases st <;> simp [subblocks] at sub
  case branch => rcases sub with rfl|rfl <;> simp <;> omega
  case matchValue =>
    obtain ⟨a,n,hit⟩ := sub
    have lt := Array.sizeOf_lt_of_mem hit
    simp at lt
    simp; omega
  all_goals subst b; simp; omega

private theorem items (env fn mode body) : pureBlock env fn body mode = .ok () ↔
    ∀ st ∈ body, pureStmt env fn st mode = .ok () := by
  rw [pureBlock]
  simp only [both,pure,Except.pure,and_true]
  exact Scope.each_iff

private theorem statement_step (env fn mode st) : pureStmt env fn st mode = .ok () ↔
    Allows env fn mode st ∧ ∀ sub ∈ nested st, pureStmt env fn sub mode = .ok () := by
  simp only [nested,Array.forall_mem_flatten,←items]
  cases st <;> rw [pureStmt]
  case matchValue t val arms =>
    simp only [both,pure,Except.pure,and_true]
    change (_ ∧ Scope.each arms (fun a => pureBlock env fn a.2.2 mode) = .ok ()) ↔ _
    simp only [Allows,Action,values,subblocks,Scope.each_iff,Array.forall_mem_map]
    simp [pure_expr_iff]
  case ret s val =>
    cases val <;> simp [Allows,Action,values,subblocks,pure_expr_iff,pure,Except.pure,Option.toArray,both]
    intro _; rfl
  case store root index value =>
    simp [Allows,Action,values,subblocks,pure_expr_iff,condition,failAt,Scope.Windows.incoming_iff,
      pure,Except.pure,both,and_assoc]
  all_goals simp [Allows,Action,values,subblocks,pure_expr_iff,failAt,pure,Except.pure,both]

theorem pure_stmt_iff (env fn mode st) : pureStmt env fn st mode = .ok () ↔ Statement env fn mode st :=
  Tree.exact_check sizeOf nested_smaller (statement_step env fn mode) st

/-- All nested statements satisfy their own write and read policies,
    including branch conditions, inactive match arms and loop bodies. -/
theorem pure_block_iff (env fn mode body) : pureBlock env fn body mode = .ok () ↔ Body env fn mode body := by
  simp only [items,Body,pure_stmt_iff]

def Occurs (body : Array Stmt) (st : Stmt) := ∃ head ∈ body, Tree.Contains nested head st

theorem Body.permits (self : Body env fn mode xs) (hit : Occurs xs st) : Allows env fn mode st := by
  obtain ⟨start,mem,path⟩ := hit
  exact self start mem st path

theorem Body.store (self : Body env fn mode xs) (hit : Occurs xs (.store root index value)) :
    mode = .editable ∧ ParentRoot fn root := (self.permits hit).1

theorem Body.expression (self : Body env fn mode xs) (hit : Occurs xs st) (e : arg ∈ values st)
    (path : Tree.Contains (operands fn mode) arg sub) : Read env fn mode sub :=
  (self.permits hit).2 _ e _ path

end ViveProofs.Scheduling.Workers
