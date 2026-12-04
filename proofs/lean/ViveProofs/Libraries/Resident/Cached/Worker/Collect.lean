-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Worker.Install

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Worker

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {w : Window} {m : Memory} {hooks : Hooks} {mode : Bool}
  (g : Layout p q hooks.projection mode) (valid : w.Valid w.initial) (methods : Methods hooks g pol w)
  {ks : Storage} {t : Memory}

include g methods

private theorem refuse (ready : Ready hooks.projection ks)
    (failed : ∀ ok next_, Retired mode hooks w.n ks t ok next_ → Outcome w hooks mode pol m false w.initial next_)
    (s : Bank) : Work p pol q mode w hooks m t 15 (storage w mode ks none s) := by
  have body := g.body
  cases mode with
  | false =>
    rw [g.cleanup.plain] at body
    refine clear (body.site 15) (v := .buffer w.n ks) rfl ?_
    exact At.finish (body.site 16) (w.childArgs w.initial) rfl ⟨_,rfl,failed _ _ ⟨rfl,rfl⟩⟩
  | true =>
    obtain ⟨worker,impl,eq⟩ := g.cleanup.supplied
    have method_ := methods.settle
    rw [eq] at method_ body
    obtain ⟨_,rs,next_,ran,post⟩ := Settle.worker (m := t) (cap := w.n) impl method_ ready
    refine At.call worker (body.site 15) (·.set 7 none) ran rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    simp only [ite_self]
    exact At.finish (body.site 17) (w.childArgs w.initial) rfl ⟨_,rfl,failed _ _ ⟨rs,rfl,post⟩⟩

include valid in
private theorem planner (input : Scanned w hooks pol m true ks t) (s : Bank) :
    Work p pol q mode w hooks m t 7 (storage w mode ks none s) := by
  obtain ⟨_,plan,next_,ran,post⟩ := Planner.Choice.run (m := t) (pol := pol) (v := input.rows) g.compute methods.strategy
  refine At.call g.plan (g.body.site 7) (·.set (slot mode) (plan.map Plan.value)) ran (by cases mode <;> rfl)
    (by exact Nat.le_refl 2) (restore_set (by simp) (by cases mode <;> rfl)) ?_
  cases plan with
  | none =>
    exact At.rebase (refuse g methods input.valid (fun _ _ c => .planning input post c)) (by cases mode <;> rfl)
  | some candidate => exact At.rebase (prepared g valid methods input post) (by cases mode <;> rfl)

include valid in
private theorem complete {flag : Bool} (input : Scanned w hooks pol m flag ks t) (s : Bank) :
    Work p pol q mode w hooks m t 6 (collected w mode ks flag s) := by
  refine At.eq (g.body.site 6) (Settle.bit flag) (by cases mode <;> rfl) ?_ ?_
  · intro ok
    have eq : flag = true := by cases flag <;> simp_all [Settle.bit]
    subst flag
    exact At.rebase (planner g valid methods input) (by cases mode <;> rfl)
  · intro no
    have eq : flag = false := by cases flag <;> simp_all [Settle.bit]
    subst flag
    exact At.rebase (refuse g methods input.valid fun _ _ c => .projection input c) (by cases mode <;> rfl)

include valid in
theorem collect (large : 1 < w.n) (allowed : Stable.Scratch.permits pol m w.n) (s : Bank) :
    Work p pol q mode w hooks m (allocate m w.n) 4 ((borrowed w mode s).set 7 (Project.slot w #[])) := by
  obtain ⟨_,flag,keys,t,ran,reads⟩ := Project.worker (m := allocate m w.n) g.collect valid methods.project
  have input : Scanned w hooks pol m flag keys t := ⟨large,allowed,reads⟩
  refine At.call g.project (g.body.site 4) (fun s => (s.set 7 (Project.slot w keys)).set 5 (Project.flag flag))
    ran (by cases mode <;> rfl) (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) (by cases mode <;> rfl)) ?_
  refine dropSlice (g.body.site 5) w w.initial (by cases mode <;> rfl) ?_
  exact At.rebase (complete g valid methods input) (by cases mode <;> rfl)

end Worker

end ViveProofs.Libraries.Resident.Cached
