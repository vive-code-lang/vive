-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PackedPredicate.Mask
import Init.Data.BitVec.Bitblast

namespace ViveProofs.Optimization.PackedPredicate
open Vive.Core PackedPredicate

/-- Above any required bit of the threshold, the mask and threshold agree. -/
private theorem above {mask k : BitVec w} (top : mask &&& (k ||| -k) = k)
    (set : k.getLsbD i = true) (ij : i ≤ j) :
    mask.getLsbD j = k.getLsbD j := by
  by_cases used : j < w
  · have full : (k ||| -k).getLsbD j = true := by
      rw [BitVec.getLsbD_or]
      by_cases same : i = j
      · simp [←same,set]
      · have below : ∃ t < j, k.getLsbD t = true := ⟨i, by omega, set⟩
        rw [BitVec.getLsbD_neg]
        simp [used,below]
    simpa only [BitVec.getLsbD_and,full,Bool.and_true] using
      congrArg (fun x : BitVec w => x.getLsbD j) top
  · simp [show w ≤ j by omega]

/-- At each set bit, dividing by its place value makes both bounds equal. -/
private theorem threshold {mask k x : BitVec w} (top : mask &&& (k ||| -k) = k) :
    k ≤ x &&& mask ↔ x &&& k = k := by
  constructor
  · intro test
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and]
    cases set : k.getLsbD i with
    | false => simp
    | true =>
      have high : mask.toNat / 2^i = k.toNat / 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_div_two_pow]
        exact above top set (by omega)
      have same : (x &&& mask).toNat / 2^i = k.toNat / 2^i := by
        apply Nat.le_antisymm
        · rw [←high,BitVec.toNat_and,Nat.and_div_two_pow]
          exact Nat.and_le_right
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
            (Nat.le_trans (Nat.div_mul_le_self ..) test)
      have hit : (x &&& mask).getLsbD i = k.getLsbD i := by
        simp only [BitVec.getLsbD,Nat.testBit_to_div_mod,same]
      simpa only [BitVec.getLsbD_and,above top set (Nat.le_refl i),set] using hit
  · intro hit
    apply Nat.le_of_testBit
    intro i set
    change (x &&& mask).getLsbD i = true
    rw [BitVec.getLsbD_and,above top set (Nat.le_refl i),←BitVec.getLsbD_and,hit]
    exact set

private theorem matched {mask k x : UInt64} (top : mask &&& (k ||| -k) = k) :
    decide (k ≤ x &&& mask) = (x &&& k == k) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,beq_iff_eq,←UInt64.toBitVec_inj]
  exact threshold (x := x.toBitVec) (congrArg UInt64.toBitVec top)

/-- The selected equality preserves both branch directions for every loaded word. -/
theorem equality_sound {test : ByteScan.Test UInt64} {mask : UInt64} {e : Equality}
    (found : equality? test mask = some e) (word : UInt64) :
    test.acceptsWord test.bound (word &&& mask) = ((word &&& e.mask == e.bits) == e.onTrue) := by
  unfold equality? at found
  split at found
  · rename_i eq
    cases Option.some.inj found
    simp [ByteScan.Test.acceptsWord,beq_iff_eq.mp eq,IR.Cmp.eval,BEq.comm]
  · dsimp only at found
    obtain ⟨⟨nowrap,top⟩,eq⟩ := Option.ite_none_right_eq_some.mp found
    cases Option.some.inj eq
    rw [←matched top]
    clear found eq top
    obtain ⟨cmp,b,left,truth⟩ := test
    have size := b.toNat_lt
    cases cmp <;> cases left <;> cases truth <;>
      simp [ByteScan.Test.acceptsWord,IR.Cmp.eval,←decide_not,UInt64.lt_iff_toNat_lt,
        UInt64.le_iff_toNat_le,UInt64.toNat_add] at * <;> omega

end ViveProofs.Optimization.PackedPredicate
