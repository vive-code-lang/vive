-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Advance
import ViveProofs.Renderer.Motion.Rebase

/-! Incrementing a cached word at the loop latch establishes its
    equation at the next header. Only this private cell changes. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {n : Need} {f : Linear} {v : Scoped.View}

private theorem clear (facts : Facts n a s) (word : UInt64) :
    Facts (n.clear a p) a (put s (a p) (cell word)) := by
  constructor
  · intro x hit
    obtain ⟨prev,ne⟩ := List.mem_filter.mp hit
    have distinct : a p ≠ a x := bne_iff_ne.mp ne
    simpa only [Set,put,if_neg distinct] using facts.inputs _ prev
  · intro m hit
    obtain ⟨prev,ne⟩ := List.mem_filter.mp hit
    apply kept _ (facts.saved _ prev)
    intro x hx
    have distinct : a p ≠ a x := bne_iff_ne.mp (List.all_eq_true.mp ne x hx)
    exact if_neg distinct

theorem advanced (hidden : Hidden v keys) (can : CanAdvance keys v.inner n f) (ready : Ready keys n v.inner s)
    (delta : UInt64) :
    ∃ t, v.cut t = v.cut s ∧ Ready keys (n.after v.inner f delta) v.inner t ∧
      ∀ k, (bump f.key delta).exec v.inner k (State.enter [] s) = k (State.enter [] t) := by
  obtain ⟨x,base,key⟩ := (equation f).mp (ready.2.saved _ can.1)
  let y := f.eval x + delta
  let target := v.inner f.key
  let t := put s target (cell y)
  have prev : Facts (n.clear v.inner f.key) v.inner t := clear ready.2 y
  have fresh : Stored v.inner t (f.advance delta).memo := by
    apply (equation _).mpr
    refine ⟨x,?_,?_⟩
    · simpa only [Linear.advance,t,target,put,if_neg can.2.2] using base
    · rw [advance_eval]
      simp [t,target,y,Linear.advance,put]
  exact ⟨t,Scoped.hidden _ _ (hidden _ can.2.1),⟨allocate ready.1 y,prev.inputs,
    List.forall_mem_cons.mpr ⟨fresh,prev.saved⟩⟩,increased key delta⟩

end ViveProofs.Renderer.Motion
