-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Iterations
import ViveProofs.Renderer.Views.Relocate.Guard
import ViveProofs.Renderer.Views.Relocate.Address

/-! The two ordered preludes recover the sample by loading its
    scalar source before the last store or its destination afterwards. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Program (Passage)
variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m : Heap}
variable (a : Inputs c j s)
include a

private theorem lastLane (part_ : p.terminal? = none) (room : Room j) (lt : j.skip < j.laps.toNat) (ran : j.history m j.skip = some o)
    (read : j.view.load? o.heap (j.address j.src j.skip) = some x) :
    p.finish j w s m = some (point c s .put (during j j.skip (wordValue x.toUInt64)) o.heap) := by
  have ok := (front a (last:=previous c s) room lt read).run
  unfold point at ok
  simp only [Plan.finish,Plan.copied,Plan.resume,part_,ran,a.publish,c.first,bind,Option.bind,ok]
  rfl

omit a in
theorem lastWrite (positive : 0 < j.laps.toNat) (trace : j.history m j.laps.toNat = some state) :
    ∃ x, j.view.load? state.heap (j.address j.dst j.skip) = some x ∧ state.last = some x := by
  have n : j.laps.toNat = j.skip+1 := by unfold Job.skip; omega
  rw [n] at trace
  obtain ⟨before,_,step_⟩ := Option.bind_eq_some.mp trace
  obtain ⟨x,_,tail⟩ := Option.bind_eq_some.mp step_
  obtain ⟨next,write,e⟩ := Option.bind_eq_some.mp tail
  cases Option.some.inj e
  exact ⟨x,by simp [load_store write],rfl⟩

private theorem published (b : UInt8) :
    (putWord w.vars s c.route.sample b.toUInt64).bind (fun t => p.publish j w.vars t j.laps.toNat) =
      some (board c s (frame j j.laps.toNat (wordValue b.toUInt64))) := by
  have h := a.sampleSlot (frame j 0 (previous c s)) b
  rw [a.initial] at h
  simp [h,a.published]

theorem replay (take : j.test p.minimum) (ready : Covered j.view base m) :
    ∃ target, p.finish j w s m = some target ∧
      Passage find C.Views.Packed.portable (p.cost w j + 1) (.go w ⟨p.fallback,s,m⟩ ks) (.go w target ks) := by
  obtain ⟨_,room,atLeast⟩ := takes.mp take
  rcases c.complete with part_ | all
  · have lt : j.skip < j.laps.toNat := by unfold Job.skip; omega
    obtain ⟨o,has,live⟩ := reached room ready (Nat.le_of_lt lt)
    obtain ⟨x,read⟩ := live.load (within room.src lt)
    have path := iterations a room j.skip (Nat.le_of_lt lt) has
    have final_ := (active a (last:=valueOf c s o) lt).then_ (front a room lt read)
    have chain := (path.then_ final_).pass (find := find) (ks:=ks)
    have len : p.front w+1+p.lapSteps w*j.skip = p.cost w j + 1 := by simp [Plan.cost,part_]; omega
    refine ⟨_,lastLane a part_ room lt has read,?_⟩
    simpa only [point,a.initial,Route.label,len] using chain
  · obtain ⟨state,trace,_⟩ := reached room ready (Nat.le_refl _)
    obtain ⟨x,read,value⟩ := lastWrite (by omega) trace
    have pass := completed (find:=find) (ks:=ks) a room trace value
    refine ⟨_,?_,by simpa [Plan.cost,all] using pass⟩
    have offset : (j.low j.dst j.laps.toNat + (if j.down then 0 else j.laps.toNat-1)).toUInt64 =
        j.address j.dst j.skip := by rw [tailAddress room (by omega)]; simp
    simp only [Plan.finish,Plan.copied,Plan.resume,all,trace,offset,read,bind,Option.some_bind]
    rw [← Option.bind_assoc,published a x]
    rfl

end ViveProofs.Renderer.Views.Relocate
