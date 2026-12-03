-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Batch
import ViveProofs.Renderer.Motion.Facts

/-! Ordered execution of the private declarations. Each expression
    is defined when reached. Only its own cell changes, and every
    previously recorded value needed downstream remains valid. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Words (number)
variable {a : Address} {s : Store} {n d : Need} {m : Memo} {view : Scoped.View}

private theorem allocate (ok : Space keys a s) (v : UInt64) :
    Space keys a (put s i (cell v)) := by
  intro p h
  by_cases eq : i = a p
  · exact ⟨some v.toNat,by simp [put,eq,cell]⟩
  · simpa only [Reserved,put,if_neg eq] using ok p h

private theorem fill (m : Memo) (keeps : Same a s t (sources m.expr ++ n.cells))
    (set_ : t (a m.key) = some (cell v)) (ev : m.expr.eval (get a s) = some (number v))
    (full : Full a s (sources m.expr)) (before : Facts n a s) : Facts (n.add m) a t := by
  obtain ⟨deps,recorded⟩ := List.forall_mem_append.mp keeps
  have prev := moved recorded before
  have fresh : Stored a t m := ⟨stable_inputs deps full,v,set_,(expression deps).trans ev⟩
  exact ⟨prev.inputs,List.forall_mem_cons.mpr ⟨fresh,prev.saved⟩⟩

private theorem wrote (hit : s (a p) = some ⟨.u64,old,true⟩) (v : UInt64) :
    (State.enter [] s).write a (.outer p) v.toNat = some (State.enter [] (put s (a p) (cell v))) := by
  simp [State.write,State.lookup,State.enter,hit,guard,bind,Option.bind,Workers.word_cast,cell]

def Hidden (v : Scoped.View) (keys : List Place) := ∀ p ∈ keys, v.visible (v.inner p) = false

theorem capture (hidden : Hidden view keys) (can : CanAdd keys view.inner n m)
    (ready : Ready keys n view.inner s) :
    ∃ t, view.cut t = view.cut s ∧ Ready keys (n.add m) view.inner t ∧
      ∀ k, m.assign.exec view.inner k (State.enter [] s) = k (State.enter [] t) := by
  obtain ⟨val,ev⟩ := total (ops := .specified) m.safe (values can ready.2)
  let pos := view.inner m.key
  let t := put s pos (cell val)
  have keep : Same view.inner s t (sources m.expr ++ n.cells) :=
    fun p hp => if_neg (can.2.2 p hp)
  have set_ : t pos = some (cell val) := by simp [t,put]
  refine ⟨t,Scoped.hidden _ _ (hidden _ can.1),⟨allocate ready.1 val,fill m keep set_ ev (values can ready.2) ready.2⟩,?_⟩
  obtain ⟨old,allocated⟩ := ready.1 _ can.1
  intro k
  rw [Memo.assign,Action.exec,ev]
  change ((State.enter [] s).write _ _ val.toNat).bind k = _
  rw [wrote allocated]
  rfl

theorem sequence (batch : Batch keys view.inner d n xs) (hidden : Hidden view keys)
    (ready : Ready keys n view.inner s) :
    ∃ t, view.cut t = view.cut s ∧ Ready keys d view.inner t ∧
      ∀ k, executeWith .specified view.inner xs k (State.enter [] s) = k (State.enter [] t) := by
  induction batch generalizing s with
  | done all => exact ⟨s,rfl,⟨ready.1,enough all ready.2⟩,fun _ => rfl⟩
  | more m ok _ ih =>
    obtain ⟨t,same,after_,effect⟩ := capture hidden ok ready
    obtain ⟨u,eq,given,ran⟩ := ih after_
    exact ⟨u,eq.trans same,given,fun k => (effect _).trans (ran k)⟩

theorem batch (proof : Batch keys view.inner d n xs) (hidden : Hidden view keys)
    (ready : Ready keys n view.inner s) :
    ∃ t, view.cut t = view.cut s ∧ Ready keys d view.inner t ∧
      (Fragment.mk [] xs next).exec view.inner s = some ⟨next,t⟩ := by
  obtain ⟨t,eq,ok,ran⟩ := sequence proof hidden ready
  exact ⟨t,eq,ok,ran _⟩

end ViveProofs.Renderer.Motion
