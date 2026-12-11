-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Invocation
import ViveProofs.Renderer.Scope.Cells

/-! The caller's arguments denote visible objects. The same values
    and pointers are passed to the two sets of formals. Their child
    frames can hide different numbers of local objects. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {v : View} {xs : List Actual} {call : Invocation} {names : List Variable}

theorem actual (h : v.Inside arg.place) :
    Actual.pass arg param v.outer (v.cut s) = Actual.pass arg param v.inner s := by
  rw [Actual.pass,Actual.pass,here s h]

theorem params (h : v.Args call.args) :
    call.transferred names v.outer (v.cut s) = call.transferred names v.inner s := by
  funext i
  simp only [Invocation.transferred]
  cases arg : call.args[i]? with
  | none => rfl
  | some a =>
    cases names[i]? with
    | none => rfl
    | some _ => exact actual (h _ (List.mem_of_getElem? arg))

private theorem each (args : List Actual) (valid : v.Args args) :
    args.map (v.outer ·.place) = args.map (v.inner ·.place) := by
  induction args with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨ok,more⟩ := List.forall_mem_cons.mp valid
    simp only [List.map_cons,ok.1,ih more]

theorem distinct (h : v.Args call.args) : call.separate v.outer = call.separate v.inner := by
  unfold Invocation.separate
  rw [each (call.args.filter (·.pointer)) (fun _ x => h _ (List.mem_filter.mp x).1)]

theorem enter (h : v.Args call.args) (public_ : ∀ i, i < names.length → keep i) :
    call.enter names (clip keep fresh) v.outer (v.cut s) =
      (call.enter names fresh v.inner s).map (clip keep) := by
  simp only [Invocation.enter,Invocation.accepts,params h,distinct h]
  split
  · simp only [Option.map]
    congr 1
    funext i
    by_cases ok : i < names.length
    · simp [clip,ok,public_ i ok]
    · simp [clip,ok]
  · rfl

theorem opening (h : v.Args call.args) :
    call.enter names fresh v.outer (v.cut s) = call.enter names fresh v.inner s := by
  simp only [Invocation.enter,Invocation.accepts,params h,distinct h]

end ViveProofs.Renderer.Scoped
