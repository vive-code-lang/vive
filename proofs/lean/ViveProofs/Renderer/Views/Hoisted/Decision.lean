-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Hoisted.Condition
import ViveProofs.Renderer.Views.Hoisted.Storage

/-! The result of the actual short-circuit condition is the
    result of its enabled or disabled projection. This includes
    undefined operands skipped by C evaluation. -/
namespace ViveProofs.Renderer.Views.Hoisted
open Vive C.Views C.Views.Hoisted
open C.Scalar (Lookup Expr)
variable {get : Lookup}

private theorem truth (b : Bool) : ((C.Scalar.truth b).val != 0) = b := by cases b <;> rfl

theorem both (a b : Expr) :
    test get (.andAlso a b) = (test get a).bind (fun t => if t then test get b else some false) := by
  cases u : a.eval get
  · simp [test,Expr.eval,u]
  · rename_i x
    by_cases h : x.val = 0
    · simp [test,Expr.eval,u,h,truth]
    · cases v : b.eval get <;> simp [test,Expr.eval,u,h,v,truth]

theorem either (a b : Expr) :
    test get (.orElse a b) = (test get a).bind (fun t => if t then some true else test get b) := by
  cases u : a.eval get
  · simp [test,Expr.eval,u]
  · rename_i x
    by_cases h : x.val ≠ 0
    · simp [test,Expr.eval,u,h,truth]
    · have z := Decidable.byContradiction h
      cases v : b.eval get <;> simp [test,Expr.eval,u,z,v,truth]

private theorem inverse (e : Expr) : test get (.unary .logicalNot e) = (test get e).map (!·) := by
  cases v : e.eval get
  · simp [test,Expr.eval,v]
  · simp [test,Expr.eval,v,C.Scalar.unary,truth]
    simp only [bne,Bool.not_not]

theorem Stored.read (h : Stored vars s i b) : test (lookup vars s) (flag i) = some b := by
  unfold Stored at h
  simp only [test,flag,Expr.eval,lookup,h]
  cases b <;> rfl

theorem positive (g : Condition) (read : test get (flag g.slot) = some b) :
    test get (g.decision false) = C.Views.enabled get (g.enabled false b) := by
  cases g with
  | mk slot bounds extra =>
    change test get (flag slot) = some b at read
    cases b <;> cases extra <;>
      simp [Condition.decision,Condition.enabled,Condition.with_,C.Views.enabled,both,either,read]

def fails (get : Lookup) (e : Option Expr) := e.elim (some false) (test get)

theorem negative (g : Condition) (read : test get (flag g.slot) = some b) :
    test get (g.decision true) = fails get (g.enabled true b) := by
  cases g with
  | mk slot bounds extra =>
    change test get (flag slot) = some b at read
    cases b <;> cases extra <;>
      simp [Condition.decision,Condition.enabled,Condition.with_,fails,both,either,inverse,read]

end ViveProofs.Renderer.Views.Hoisted
