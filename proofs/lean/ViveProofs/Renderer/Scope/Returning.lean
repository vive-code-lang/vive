-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Scope.Incoming

/-! A restricted pointer can only restore a visible cell, from within
    the parameter prefix. The restored values commute with projection. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {v : View} {site : Invocation} {keep : Nat → Bool}

private theorem each (xs : List Actual) (valid : v.Args xs) :
    xs.findIdx? (fun a => a.pointer && v.outer a.place == i) =
      xs.findIdx? (fun a => a.pointer && v.inner a.place == i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,more⟩ := List.forall_mem_cons.mp valid
    simp only [List.findIdx?_cons,ok.1,ih more]

theorem referent (h : v.Args site.args) : site.referent v.outer i = site.referent v.inner i :=
  each site.args h

theorem visible (h : v.Args site.args) (hit : site.referent v.inner i = some j) :
    v.visible i ∧ j < site.args.length := by
  obtain ⟨bound,ptr,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
  have loc : v.inner site.args[j].place = i := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ptr).2
  exact ⟨loc ▸ (h _ (List.getElem_mem bound)).2,bound⟩

theorem restore (h : v.Args site.args) (kept : ∀ i, i < site.args.length → keep i) :
    site.restore v.outer (v.cut parent) (clip keep child) = v.cut (site.restore v.inner parent child) := by
  funext i
  cases hit : site.referent v.inner i with
  | none => simp [Invocation.restore,View.cut,clip,referent h,hit]
  | some j =>
    obtain ⟨yes,inside⟩ := visible h hit
    simp [Invocation.restore,View.cut,clip,referent h,hit,yes,kept j inside]

theorem external (h : v.Args site.args) :
    site.restore v.outer (v.cut parent) child = v.cut (site.restore v.inner parent child) :=
  restore (keep := fun _ => true) h (fun _ _ => rfl)

end ViveProofs.Renderer.Scoped
