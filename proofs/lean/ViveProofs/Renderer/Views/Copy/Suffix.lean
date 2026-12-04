-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Worker.Delivery
import ViveProofs.Renderer.Views.Copy.Passage

/-! The suffix reads the published output count and returns. Its
    physical result agrees with the ordinary traversal on the
    parameter prefix regardless of the values in private scratch. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy C.Views.Program
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved} {m : Heap}
variable (c : Check find w p) (a : Inputs w s j) (t : Locals)

def publish (w : Worker) (s : Slots) (t : Locals) := Paint.slot (board w s t) (w.params.length-1) t.written

def ending (c : Check find w p) (s : Slots) (t : Locals) (m : Heap) : Frame :=
  ⟨c.route.label 14,publish w s t,m⟩

private theorem exit : w.fetch p.exit = some (.assign c.route.result (Counted.operand (.name p.written)) (c.route.label 14)) :=
  c.path.2.1.symm ▸ row c 13 (by decide)

private theorem ret : w.fetch (c.route.label 14) = some (.ret true) := row c 14 (by decide)

include a in
theorem result_step : C.Views.step w ⟨p.exit,board w s t,m⟩ = .running (ending c s t m) := by
  have wr := integer (writing c.layout a t)
  unfold access at wr
  have slot_ : putWord w.vars (board w s t) c.route.result t.written = some (publish w s t) :=
    Paint.storeSlot c.layout.result (by have := a.room; simp [board]; omega)
  simp [C.Views.step,exit c,Block.eval,wr,slot_,ending]

theorem ret_step : C.Views.step w (ending c s t m) = .returned true (publish w s t) m := by
  simp [C.Views.step,ending,ret c,Block.eval]

include c a in
theorem suffix : Passage find Packed.portable 2 (.go w ⟨p.exit,board w s t,m⟩ ks) (leave true (publish w s t) m ks) := by
  have to_ : advance find w ⟨p.exit,board w s t,m⟩ ks = .go w (ending c s t m) ks := by
    simp [advance,ordinary,exit c,result_step c a]
  have get : w.fetch (ending c s t m).label = some (.ret true) := ret c
  have last : advance find w (ending c s t m) ks = leave true (publish w s t) m ks := by
    simp [advance,ordinary,get,ret_step]
  refine .step (by intro _ h; rw [exit c] at h; cases h) ?_
  rw [to_]
  refine .step (by intro _ h; rw [get] at h; cases h) ?_
  rw [last]
  exact .done

theorem same_outputs {x y : Locals} (same : x.written = y.written) :
    PrefixEq w.params.length (publish w s x) (publish w s y) := by
  constructor
  · simp [publish,Paint.slot,board]
  · intro i low
    have e : (board w s y)[i]? = (board w s x)[i]? := by
      simp [board,before (by omega : i < w.params.length+3)]
    by_cases hit : i = w.params.length-1
    · subst i
      simp [publish,Paint.slot,board,same,Array.getElem?_setIfInBounds]
    · simp [publish,Paint.slot,Ne.symm hit,e]

end ViveProofs.Renderer.Views.ByteCopy
