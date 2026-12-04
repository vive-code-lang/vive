-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Cycle
import ViveProofs.Renderer.Views.Relocate.Guard
import ViveProofs.Renderer.Views.Relocate.Backing

/-! A successful preheader joins the ordinary path immediately
    after its final load. That load supplies the last sample from
    the heap produced by the ordered helper. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Program (Passage)
variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m : Heap}
variable (a : Inputs c j s)
include a

private theorem many (room : Room j) (k : Nat) (le : k ≤ j.laps.toNat) (ran : j.history m k = some o) :
    Steps c s (7*k) .test (frame j 0 (previous c s)) m .test (cursor c s j k o) o.heap := by
  induction k generalizing o with
  | zero => cases Option.some.inj ran; exact .stop
  | succ k ih =>
    obtain ⟨before,was,step_⟩ := Option.bind_eq_some.mp ran
    obtain ⟨x,read,tail⟩ := Option.bind_eq_some.mp step_
    obtain ⟨next,write,e⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj e
    have path := ih (by omega) was
    have turn := cycle a (last:=valueOf c s before) room (show k < j.laps.toNat by omega) read write
    rw [show 7*(k+1) = 7+7*k by omega]
    exact path.then_ turn

private theorem lastLane (room : Room j) (lt : j.skip < j.laps.toNat) (ran : j.history m j.skip = some o)
    (read : j.view.load? o.heap (j.address j.src j.skip) = some x) :
    p.finish j w s m = some (point c s .put (during j j.skip (wordValue x.toUInt64)) o.heap) := by
  have ok := (front a (last:=previous c s) room lt read).run
  unfold point at ok
  simp only [Plan.finish,ran,a.publish,c.first,bind,Option.bind,ok]
  rfl

theorem replay (take : j.test p.minimum) (ready : Covered j.view base m) :
    ∃ target, p.finish j w s m = some target ∧
      Passage find C.Views.Packed.portable (p.cost j + 1) (.go w ⟨p.fallback,s,m⟩ ks) (.go w target ks) := by
  obtain ⟨_,room,atLeast⟩ := takes.mp take
  have lt : j.skip < j.laps.toNat := by unfold Job.skip; omega
  obtain ⟨o,has,live⟩ := reached room ready (Nat.le_of_lt lt)
  obtain ⟨x,read⟩ := live.load (within room.src lt)
  have path := many a room j.skip (Nat.le_of_lt lt) has
  have final_ := (active a (last:=valueOf c s o) lt).then_ (front a room lt read)
  have chain := (path.then_ final_).passage (find := find) (ks:=ks)
  have len : p.front+1+7*j.skip = p.cost j + 1 := by unfold Plan.cost; omega
  refine ⟨_,lastLane a room lt has read,?_⟩
  simpa only [point,a.initial,Route.label,len] using chain

end ViveProofs.Renderer.Views.Relocate
