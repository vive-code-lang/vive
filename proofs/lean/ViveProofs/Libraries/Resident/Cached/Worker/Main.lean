-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Worker.Collect

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Worker

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {w : Window} {m : Memory} {hooks : Hooks} {mode : Bool}
  (g : Layout p q hooks.projection mode) (valid : w.Valid w.initial) (methods : Methods hooks g pol w)

private theorem rejectSites (g : Layout p q projection mode) :
    q.code[close mode]? = some (.step (.drop 4) (reject mode) (reject mode)) ∧ q.code[reject mode]? = some (.ret false) := by
  have body := g.body
  cases mode with
  | false =>
    rw [g.cleanup.plain] at body
    exact ⟨body.site 13,body.site 14⟩
  | true =>
    obtain ⟨t,impl,eq⟩ := g.cleanup.supplied
    rw [eq] at body
    exact ⟨body.site 16,body.site 17⟩

include g valid methods in
private theorem allocateKeys (many : 1 < w.n) (s : Bank) :
    Work p pol q mode w hooks m m 3 (borrowed w mode s) := by
  have nz : w.n ≠ 0 := by omega
  have read : readArg (packed (slots mode) (borrowed w mode s)) (.reg 2) = .ok w.n.toUInt64 := by cases mode <;> rfl
  by_cases ok : Stable.Scratch.permits pol m w.n
  · refine At.advance (g.body.site 3) (ok := true) ?_ (collect g valid methods many ok s)
    simp [runOp,read,UInt64.toNat_ofNat_of_lt' w.sized,Reference.request,nz,ok.1,ok.2,
      allocate,Project.slot,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · obtain ⟨drop,ret_⟩ := rejectSites g
    have bad : (decide (m.held+w.n ≤ pol.maxElements) && pol.denyAttempt != some m.attempts) = false := by
      by_cases fits : m.held+w.n ≤ pol.maxElements
      · have eq : pol.denyAttempt = some m.attempts := by
          by_cases eq : pol.denyAttempt = some m.attempts
          · exact eq
          · exact (ok ⟨fits,eq⟩).elim
        simp [eq]
      · simp [fits]
    refine At.advance (g.body.site 3) (ok := false) (t := borrowed w mode s) (after := Stable.Scratch.deny m) ?_ ?_
    · simp [runOp,read,UInt64.toNat_ofNat_of_lt' w.sized,Reference.request,nz,bad,Stable.Scratch.deny,
        bind,pure,Except.bind,Except.pure]
    · refine dropSlice drop w w.initial (by cases mode <;> rfl) ?_
      exact At.finish ret_ (w.childArgs w.initial) (by cases mode <;> rfl) ⟨_,rfl,.unavailable many ok⟩

include g valid methods in
private theorem direct (s : Bank) : Work p pol q mode w hooks m m 1 (start w mode s) := by
  refine At.lt (g.body.site 1) (show 1 < UInt64.size by decide) w.sized rfl (by cases mode <;> rfl) ?_ ?_
  · intro many
    refine openSlice (g.body.site 2) valid (by cases mode <;> rfl) (by cases mode <;> rfl) (by cases mode <;> rfl) ?_
    exact allocateKeys g valid methods many s
  · intro short
    exact At.finish (g.body.site 10) (w.childArgs w.initial) (by cases mode <;> rfl) ⟨_,rfl,.short (Nat.le_of_not_gt short)⟩

include valid methods in
theorem run : ∃ fuel ok ys after, Returns p pol fuel (Machine.frame q (w.childArgs w.initial)) m ok (w.childArgs ys) after ∧
    Outcome w hooks mode pol m ok ys after := by
  have proof : Produces p pol (Machine.frame q (w.childArgs w.initial)) m (result w hooks mode pol m) := by
    refine Produces.start g.body (n := slots mode) (s := w.child w.initial Bank.empty) ?_ (by cases mode <;> rfl)
    refine At.write (g.body.site 0) (snapshot mode) w.n.toUInt64 (by cases mode <;> rfl) ?_
    exact At.rebase (direct g valid methods) (by cases mode <;> rfl)
  obtain ⟨fuel,ok,_,after,ran,ys,rfl,done_⟩ := proof
  exact ⟨fuel,ok,ys,after,ran,done_⟩

end Worker

end ViveProofs.Libraries.Resident.Cached
