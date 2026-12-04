-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Range
import ViveProofs.Renderer.Copying.Bytes

namespace ViveProofs.Renderer.Copying
open Vive.C.Copying

instance : Decidable (Disjoint n a b) := by unfold Disjoint; infer_instance

theorem fits_iff (pos : 0 < width) :
    fits maxSize dn sn first stop width ↔
      first < stop ∧ stop ≤ dn ∧ stop ≤ sn ∧ stop * width ≤ maxSize := by
  simp [fits, Nat.le_div_iff_mul_le pos, and_assoc]

/-- The first comparison protects the subtraction and the division
    bounds both products. No byte changes on the declining path. -/
theorem rangeResult (parsed : RangeChecked header) (pos : 0 < width)
    (overlap : Nat → Nat → Nat → Bool) (heap : Bytes α)
    (separate : fits maxSize dn sn first stop width →
      (overlap (dst+first*width) (src+first*width) ((stop-first)*width) = false ↔
       Disjoint ((stop-first)*width) (src+first*width) (dst+first*width))) :
    (readRange header).bind (·.tryRange maxSize dn sn first stop width dst src overlap heap) =
      if fits maxSize dn sn first stop width &&
          decide (Disjoint ((stop-first)*width) (src+first*width) (dst+first*width))
      then some (copied ((stop-first)*width) (src+first*width) (dst+first*width) heap)
      else none := by
  rw [parsed]
  by_cases ok : fits maxSize dn sn first stop width
  · obtain ⟨lt,_,_,bound⟩ := (fits_iff pos).mp ok
    have off := Nat.mul_le_mul_right width (Nat.le_of_lt lt)
    have len := Nat.mul_le_mul_right width (Nat.sub_le stop first)
    have o : first*width < maxSize+1 := by omega
    have n : (stop-first)*width < maxSize+1 := by omega
    simp only [Option.bind_some,Library.tryRange,ok,Bool.true_and,Nat.mod_eq_of_lt o,Nat.mod_eq_of_lt n]
    by_cases sep : Disjoint ((stop-first)*width) (src+first*width) (dst+first*width)
    · have h := bytes parsed.library (by omega : (stop-first)*width ≤ maxSize) sep heap
      rw [parsed.library] at h
      simpa [guard,sep,(separate ok).mpr sep] using h
    · have hit := mt (separate ok).mp sep
      simp [guard,sep,hit]
  · simp [guard,Library.tryRange,ok]

end ViveProofs.Renderer.Copying
