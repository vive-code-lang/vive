-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Lifetime
import Vive.C.Sync.Lock.Plan

/-! Each finite sequence of allocation decisions and lock/close observations permitted by the shared-cell protocol gives a defined issued execution. The initial physical table is restored after refusal or successful publication. The first callback’s edited value is the input to the second acquisition even after a refusal of the callback itself. -/
namespace Vive.C.Sync.Lock

variable {h : Heap} {x : Keys} {c : Config} {n : UInt64} {actor : Nat}
  (lib : Library header text)
include lib

private theorem second (again : Bool) :
    Chain header text h actor (installed h x (c.edited n)) ((values c n x).try_ again) (installed h x (c.final_ n again)) := by
  cases again
  · exact (busy lib).once
  · exact update lib

theorem edits (again : Bool) :
    Chain header text h actor (installed h x c.initial) ((values c n x).edits again) (releasedAt h x (c.final_ n again)) :=
  ((update lib).append (second lib again)).append (dropShare lib).once

theorem recoverAll (again : Bool) (room : Room h x) (open_ : Open h x) :
    Chain header text h actor (releasedAt h x (c.final_ n again)) ((values c n x).retirement again) h := by
  cases again <;> exact .cons (last lib open_) (recover lib room)

theorem physical (ready : Ready h x k) : Chain header text h actor h ((values c n x).events k) h := by
  cases k with
  | exhausted => exact .cons (fun _ no => ⟨_,exhausted lib no⟩) .nil
  | refused => exact failed lib ready
  | worked m b k =>
    have a := begin_ (c := c) (n := n) (actor := actor) lib ready.1 ready.2
    have q := edits (h := h) (x := x) (n := n) (c := c) (actor := actor) lib b
    have r := recoverAll (n := n) (c := c) (actor := actor) lib b ready.1 ready.2
    exact (((a.append ((busy lib).repeat_ m)).append q).append ((stale lib).repeat_ k)).append r

theorem Plan.completes (proof : Plan p sym c) (ready : Ready h x k)
    (choices : offers h actor service 0 ((values c n x).events k)) (budget : ((values c n x).events k).length ≤ fuel) :
    ∃ es, Issued header text service 0 h ((values c n x).events k) h es ∧
      execute p sym header text modes (args n) service h fuel =
        some ⟨returned n ((values c n x).answer k),(values c n x).events k,h,es⟩ := by
  obtain ⟨es,trace⟩ := (physical lib ready).served choices
  exact ⟨es,trace,proof.executes n x k trace budget⟩

end Vive.C.Sync.Lock
