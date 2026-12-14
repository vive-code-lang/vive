-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Route

namespace Vive.Core.Reference.ByteOrigin
variable [Measure] {p : Checked} {q : CheckedProc} {s t : Slots} {i : Nat}

def ScaledRoute (p : Checked) (q : CheckedProc) (s t : Slots) (i : Nat) (ids : List Nat) :=
  ∀ v, Present t[i]! v → ∃ j ∈ ids, Derived s[j]! (span p q i v) (stride p q j)

theorem Routed.scales (route : Routed s t i ids) (good : compatible p q i ids) : ScaledRoute p q s t i ids := by
  intro v seen
  obtain ⟨j, has, source⟩ := route v seen
  refine ⟨j, has, source.scale (positive p q j) ?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp good j has) with same | bound
  · simp only [beq_iff_eq.mp same,Nat.le_refl]
  · exact of_decide_eq_true bound

private theorem original (has : Present s[i]! v) (dst src : Nat) :
    ∃ j ∈ sources dst src i, Derived s[j]! (span p q i v) (stride p q j) :=
  ⟨i, by unfold sources; split <;> simp, .sized has _⟩

theorem ScaledRoute.narrowed (ha : a ≤ stride p q src) (hb : stride p q dst ≤ b)
    (part : Narrowed s t src dst a b) : ScaledRoute p q s t i (sources dst src i) := by
  rcases part with rfl | ⟨u,v,whole,rfl,within⟩
  · exact fun _ h => original h dst src
  intro w seen
  rcases seen.set with ⟨eq, child⟩ | ⟨_, prior⟩
  · cases child.view
    subst i
    refine ⟨src, by simp [sources], u, .here (readByteView_iff.mp whole), ?_⟩
    exact (u.extent_mono ha).then (within.then (v.extent_mono hb))
  · exact original prior dst src

end Vive.Core.Reference.ByteOrigin
