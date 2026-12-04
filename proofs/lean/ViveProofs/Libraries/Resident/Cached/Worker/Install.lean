-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Worker.State

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Worker

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {w : Window} {m : Memory} {hooks : Hooks} {mode : Bool}
  (g : Layout p q hooks.projection mode) (valid : w.Valid w.initial) (methods : Methods hooks g pol w)

variable {ks : Storage} {before t : Memory} {candidate : Plan} (input : Scanned w hooks pol m true ks before)
  (built : Planner.Computed hooks.strategy input.rows pol before (some candidate) t)

include g valid input built in
private theorem store (done_ : Retired mode hooks w.n ks t true next_) (s : Bank) :
    Work p pol q mode w hooks m next_ 9 (position w mode candidate s) := by
  have ready := built.sorted _ rfl
  have room := ready.fits
  have ord := ready.sorted
  rw [input.width] at ord room
  obtain ⟨_,ys,ran,post⟩ := Installing.worker (m := next_) (pol := pol) g.apply_ valid candidate room (Stable.Run.full ord).1
  refine At.call g.install (g.body.site 9) (fun s => (s.set 0 (w.root ys)).set (slot mode) none) ran
    (by cases mode <;> rfl) (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) (by cases mode <;> rfl)) ?_
  exact At.finish (g.body.site 10) (w.childArgs ys) (by cases mode <;> rfl) ⟨ys,rfl,.sorted input built done_ post⟩

include g valid methods input built in
theorem prepared (s : Bank) : Work p pol q mode w hooks m t 8 (storage w mode ks candidate s) := by
  have body := g.body
  cases mode with
  | false =>
    rw [g.cleanup.plain] at body
    refine clear (body.site 8) (v := .buffer w.n ks) rfl ?_
    exact At.rebase (store g valid input built ⟨rfl,rfl⟩) rfl
  | true =>
    obtain ⟨worker,impl,eq⟩ := g.cleanup.supplied
    have method_ := methods.settle
    rw [eq] at method_ body
    obtain ⟨_,rs,next_,ran,post⟩ := Settle.worker (m := t) (cap := w.n) impl method_ input.valid
    refine At.call worker (body.site 8) (·.set 7 none) ran rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    cases ok : rs.all id with
    | true =>
      exact At.rebase (store g valid input built ⟨rs,ok.symm,post⟩) rfl
    | false =>
      refine clear (body.site 18) (v := candidate.value) rfl ?_
      rw [Plan.release]
      exact At.finish (body.site 19) (w.childArgs w.initial) rfl ⟨_,rfl,.declined input built ⟨rs,ok.symm,post⟩⟩

end Worker

end ViveProofs.Libraries.Resident.Cached
