-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Leads
import Vive.Core.Reference.Library.Bytes.Lanes.Shift

/-! Counting high zero bits in the lane mask yields a nonempty
    run when the first octet is ASCII. Every skipped byte has
    its high bit clear. -/
namespace Vive.Core.Reference.Library.UTF8

namespace ASCII
open Bytes.Lanes (flag lane bytes)
def count (x : UInt64) := (Vive.BitEnd.high.count x).toNat/8
def size (w : UInt64) := count (Mask.highs w)

private theorem count_of (h : x ≠ 0) : count x = (63-x.toNat.log2)/8 := by
  have e : (x==0) = false := beq_eq_false_iff_ne.mpr h
  rw [count,Vive.BitEnd.count,e]
  change (63-x.toNat.log2).toUInt64.toNat/8 = _
  rw [UInt64.toNat_ofNat_of_lt' (show 63-x.toNat.log2 < 2^64 by omega)]

private theorem lt (x : UInt64) (read : i < count x) : lane x (7-i)=0 := by
  by_cases none : x=0
  · simp [none]
  have nz : x.toNat≠0 := fun h => none (UInt64.toNat_inj.mp h)
  rw [count_of none] at read
  have small : x.toNat.log2 < Endian.bits (7-i) := by unfold Endian.bits; omega
  have less : x.toNat < Endian.radix (7-i) := by rw [Endian.power]; exact (Nat.log2_lt nz).mp small
  simp [lane,Endian.digit,Nat.div_eq_of_lt less]

private theorem leading (h : lane x 7=0) : 0 < count x := by
  by_cases none : x=0
  · rw [none]; decide
  have nz : x.toNat≠0 := fun h => none (UInt64.toNat_inj.mp h)
  have top := Bytes.Lanes.top x
  rw [h] at top
  change 0 = x.toNat / 2^56 at top
  have small := (Nat.log2_lt nz).mpr (show x.toNat<2^56 by omega)
  rw [count_of none]; omega

set_option maxRecDepth 2048 in
private theorem mask {a : UInt8} (h : a.toNat<128) : a &&& 128=0 :=
  Bytes.Lanes.byByte (P := fun b => b.toNat<128 → b &&& 128=0) (by decide +kernel) a h

theorem nonzero (a : ascii (head (bytes w))) : 0<size w := by
  apply leading
  rw [Mask.highs,Bytes.Lanes.band,Bytes.Lanes.highAt (by decide)]
  exact mask a

theorem all (h : i < size w) : ascii (bytes w i).toNat := by
  have e := lt (Mask.highs w) h
  have marked := Mask.top w (7-i)
  rw [flag,e] at marked
  have no : ¬128≤Mask.val w (7-i) := of_decide_eq_false marked.symm
  exact Nat.lt_of_not_ge no

theorem clean {f : Octets} (h : ∀ i<n, ascii (f i).toNat) : Clean f n := by
  induction n generalizing f with
  | zero => exact .empty _
  | succ n ih =>
    obtain ⟨scalar,le⟩ := single (f := f) (h 0 (by omega)) (show 0<n+1 by omega)
    refine .more scalar ?_
    rw [le,Nat.add_sub_cancel]
    exact ih (fun j lt => h (1+j) (by omega))

theorem skip (a : ascii (head (bytes w))) :
    0<size w ∧ size w≤8 ∧ Clean (bytes w) (min n (size w)) := by
  refine ⟨nonzero a,?_,clean (fun _ lt => all (Nat.lt_of_lt_of_le lt (Nat.min_le_right ..)))⟩
  unfold size
  by_cases empty : Mask.highs w=0
  · rw [empty]; decide
  · rw [count_of empty]; omega
end ASCII

end Vive.Core.Reference.Library.UTF8
