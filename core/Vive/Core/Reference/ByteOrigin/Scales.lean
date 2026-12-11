-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Route

namespace Vive.Core.Reference.ByteOrigin
open Interleaving.Objects (scale)
variable [Measure] {p : Checked} {q : CheckedProc} {s t : Slots} {i : Nat}

def ScaledRoute (p : Checked) (q : CheckedProc) (s t : Slots) (i : Nat) (ids : List Nat) :=
  ∀ v, Present t[i]! v → ∃ j ∈ ids, Derived s[j]! (span p q i v) (stride p q j)

theorem Routed.scales (route : Routed s t i ids) (good : compatible p q i ids) : ScaledRoute p q s t i ids := by
  intro v seen
  obtain ⟨j, has, source⟩ := route v seen
  refine ⟨j, has, source.scale _ _ (positive p q j) ?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp good j has) with same | bound
  · simp only [beq_iff_eq.mp same,Nat.le_refl]
  · exact of_decide_eq_true bound

private theorem original (has : Present s[i]! v) (dst src : Nat) :
    ∃ j ∈ sources dst src i, Derived s[j]! (span p q i v) (stride p q j) :=
  ⟨i, by unfold sources; split <;> simp, .sized has _⟩

private theorem narrowed (ha : a ≤ stride p q src) (hb : stride p q dst ≤ b)
    (whole : readByteView s src = .ok u) (region : v.region = u.region) (lower : u.start ≤ v.start)
    (upper : v.start + v.length * b ≤ u.start + u.length * a) :
    ScaledRoute p q s (s.set! dst (some (.byteView v))) i (sources dst src i) := by
  intro w seen
  rcases seen.set with ⟨eq, child⟩ | ⟨_, prior⟩
  · cases child.view
    subst i
    refine ⟨src, by simp [sources], u, .here (readByteView_iff.mp whole), ?_⟩
    simp only [span, extent_scale]
    refine ⟨region, lower, ?_⟩
    have left := Nat.mul_le_mul_left u.length ha
    have right := Nat.mul_le_mul_left v.length hb
    simp only [scale]
    omega
  · exact original prior dst src

theorem ScaledRoute.opened (raw : runOp policy s m (.object (.view dst src first count repr_)) = .ok out)
    (fit : repr_.parentStride ≤ stride p q src ∧ stride p q dst ≤ repr_.childStride) : ScaledRoute p q s out.slots i (sources dst src i) := by
  rcases Interleaving.Objects.openedRange raw with eq | ⟨parent, child, read, put, region, lower, upper⟩
  · rw [eq]; exact fun _ h => original h dst src
  · rw [put]
    exact narrowed fit.1 fit.2 read region lower upper

theorem ScaledRoute.projected (raw : runOp policy s m (.object (.project dst src index pr)) = .ok out)
    (good : pr.parent.layout.size ≤ stride p q src ∧ stride p q dst ≤ pr.layout.size ∧
      pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size) :
    ScaledRoute p q s out.slots i (sources dst src i) := by
  rcases Interleaving.Objects.projectedRange raw good.2.2 with eq | ⟨parent, child, read, put, region, lower, upper⟩
  · rw [eq]; exact fun _ h => original h dst src
  · rw [put]
    exact narrowed good.1 good.2.1 read region lower upper

end Vive.Core.Reference.ByteOrigin
