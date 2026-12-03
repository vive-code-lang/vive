-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions

/-! Joining frames preserves the identity of each live position and
    the liveness of its exact declared descriptors. -/
namespace Vive.Core.Typing

variable {g : Env} {a b : Frame} {i : Nat}

private theorem Fits.position (incl : Fits g a b) (bound : i < g.slots.size) (owns : (g.ty i).isLoan = false)
    (active : Holds b i true) : a[i]? = b[i]? := by
  have hi : i < a.size := incl.1.symm ▸ bound
  have hj : i < b.size := incl.2.1.symm ▸ bound
  have widen := incl.get i
  rw [getElem?_pos a i hi,getElem?_pos b i hj] at widen ⊢
  rcases widen with eq | ⟨_,bad,_⟩ | ⟨_,borrow,_⟩
  · exact congrArg some eq
  · change b[i] = .maybeScalar at bad
    simp [Holds,Found,hj,bad,occupied] at active
  exact Bool.noConfusion (owns.symm.trans borrow)

private theorem Fits.descriptor (incl : Fits g a b) (bound : i < g.slots.size) (keep : forgettable (g.slot i) = false)
    (active : Holds a i true) : Holds b i true := by
  have hi : i < a.size := incl.1.symm ▸ bound
  have hj : i < b.size := incl.2.1.symm ▸ bound
  have widen := incl.get i
  rw [getElem?_pos a i hi,getElem?_pos b i hj] at widen
  simp only [Option.getD_some] at widen
  rcases widen with eq | ⟨no,_⟩ | ⟨_,_,born,_⟩
  · simpa [Holds,hi,hj,eq] using active
  · exact Bool.noConfusion (keep.symm.trans no)
  have live_ {v} (good : unprojected v) : occupied v := by
    unfold unprojected at good
    split at good <;> first | contradiction | rfl
  exact ⟨b[i],getElem?_pos _ _ _,live_ born⟩

theorem Positioned.weaken (valid : Positioned g a) (sig : Signature g) (layout : g.slots = g.caller.slots.toArray)
    (keep : Protects g) (incl : Fits g a b) : Positioned g b := by
  intro i src owns issued here
  have bound := roots_bound issued
  have same := incl.position bound owns here
  obtain ⟨look,parents⟩ := valid i src owns issued (by unfold Holds; rw [same]; exact here)
  refine ⟨same.symm.trans look,fun j member => ?_⟩
  obtain ⟨inside,loan⟩ := sig.parent layout bound owns issued member
  exact incl.descriptor inside (keep _ inside loan) (parents j member)

end Vive.Core.Typing
