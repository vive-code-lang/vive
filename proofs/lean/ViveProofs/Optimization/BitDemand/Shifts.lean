-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Bits

/-! A shift observes the low six count bits. For an interval of possible counts the source mask is the union of the reversed result masks. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open SSA.WordFacts (Known Matches exact_of_eq)
open Vive.Core.BitDemand (shifts)

private theorem count (a : UInt64) : a &&& 63 = a % 64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 6

theorem Agrees.counts (h : Agrees 63 a b) : a % 64 = b % 64 := by
  simpa only [Agrees,count] using h

theorem Agrees.left (h : Agrees (need >>> n) a b) : Agrees need (a <<< n) (b <<< n) := by
  apply agrees
  intro i hit
  simp only [shl]
  by_cases small : i < n.toNat % 64
  · simp [small]
  · have mask : bit (need >>> n) (i - n.toNat%64) := by
      simpa [shr,show n.toNat%64 + (i - n.toNat%64) = i by omega]
    rw [h.at mask]

theorem Agrees.right (h : Agrees (need <<< n) a b) : Agrees need (a >>> n) (b >>> n) := by
  apply agrees
  intro i hit
  simp only [shr]
  by_cases outside : 64 ≤ n.toNat % 64 + i
  · rw [past a outside,past b outside]
  · apply h.at
    simp [shl,show n.toNat%64 + i < 64 by omega,show n.toNat%64 + i - n.toNat%64 = i by omega,hit]

private def reverseMask (f : IR.Bin) (m n : UInt64) :=
  if f matches .shl then m >>> n else m <<< n

private def span (k : Known) := if k.high < 64 then (k.low.toNat,k.high.toNat) else (0,63)

private def merge (f : IR.Bin) (m : UInt64) (s : UInt64) (i : Nat) := s ||| reverseMask f m i.toUInt64

private theorem merged (xs : List Nat) (seed : UInt64) :
    bit (xs.foldl (merge f m) seed) i ↔ bit seed i ∨ ∃ j ∈ xs, bit (reverseMask f m j.toUInt64) i := by
  induction xs generalizing seed with
  | nil => simp
  | cons j xs ih => simp [ih,merge,or_assoc]

private theorem upward (small : i < 64) :
    bit (x ||| -x) i ↔ ∃ j, bit x j ∧ j ≤ i := by
  rw [bor,Bool.or_eq_true]
  by_cases here : bit x i
  · exact iff_of_true (.inl here) ⟨i,here,Nat.le_refl i⟩
  change bit x i ∨ (-x.toBitVec).getLsbD i ↔ _
  rw [BitVec.getLsbD_neg]
  change bit x i ∨ (bit x i ^^ decide (i < 64) && decide (∃ j < i, bit x j)) ↔ _
  simp only [here,small,Bool.false_eq_true,decide_true,Bool.true_and,Bool.false_xor,decide_eq_true_eq,false_or]
  exact ⟨fun ⟨j,lt,hit⟩ => ⟨j,hit,Nat.le_of_lt lt⟩,
    fun ⟨j,hit,le⟩ => ⟨j,Nat.lt_of_le_of_ne le (fun e => here (e ▸ hit)),hit⟩⟩

/-- Reversing all 64 shifts fills down from the highest bit or up from the lowest. -/
private theorem full_range (f : IR.Bin) (m : UInt64) :
    (if f matches .shl then SSA.WordFacts.through m else m ||| -m) =
      (List.range' 0 64).foldl (merge f m) 0 := by
  apply ext; intro i small
  apply Bool.eq_iff_iff.mpr
  rw [merged]
  simp only [zero,Bool.false_eq_true,false_or,List.mem_range'_1,Nat.zero_le,true_and,Nat.zero_add]
  have cast (j : Nat) (h : j < 64) : j.toUInt64.toNat % 64 = j := by
    simp [Nat.mod_eq_of_lt h]
  unfold reverseMask
  by_cases h : (f matches .shl) <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · rw [SSA.WordFacts.through_iff]
    constructor
    · rintro ⟨j,hit,le⟩
      have size := inside hit
      refine ⟨j-i,by omega,?_⟩
      simpa only [shr,cast (j-i) (by omega),Nat.sub_add_cancel le] using hit
    · rintro ⟨j,lt,hit⟩
      rw [shr] at hit
      exact ⟨_,hit,by omega⟩
  · rw [upward small]
    constructor
    · rintro ⟨j,hit,le⟩
      refine ⟨i-j,by omega,?_⟩
      rw [shl,cast (i-j) (by omega)]
      simp [small,show ¬ i < i-j by omega,Nat.sub_sub_self le,hit]
    · rintro ⟨j,lt,hit⟩
      rw [shl,Bool.and_eq_true] at hit
      exact ⟨_,hit.2,Nat.sub_le ..⟩

private theorem formula (k : Known) :
    shifts f m k = if k.low = k.high then reverseMask f m (k.low % 64) else
      (List.range' (span k).1 ((span k).2+1 - (span k).1)).foldl (merge f m) 0 := by
  unfold shifts
  by_cases same : k.low = k.high
  · simp [same,reverseMask,Id.run,pure] <;> rfl
  · simp only [same,beq_iff_eq,↓reduceIte]
    generalize h : (if k.high < 64 then (k.low.toNat,k.high.toNat) else (0,63)) = p
    obtain ⟨lo,hi⟩ := p
    by_cases full : lo = 0 ∧ hi = 63
    · obtain ⟨rfl,rfl⟩ := full
      simp only [span,h]
      exact full_range f m
    · simp [full,span,h,merge,reverseMask,Std.Range.forIn_eq_forIn_range',Std.Range.size,
        List.forIn_yield_eq_foldl,Id.run,bind,pure] <;> rfl

private theorem range (facts : Matches k n) :
    (n % 64).toNat ∈ List.range' (span k).1 ((span k).2+1-(span k).1) := by
  have lo := UInt64.le_iff_toNat_le.mp facts.lower
  have hi := UInt64.le_iff_toNat_le.mp facts.upper
  unfold span
  split
  · rename_i small
    have h := UInt64.lt_iff_toNat_lt.mp small
    change k.high.toNat < 64 at h
    simp only [List.mem_range'_1,UInt64.toNat_mod,show (64 : UInt64).toNat = 64 from rfl]
    omega
  · simp only [List.mem_range'_1,UInt64.toNat_mod,show (64 : UInt64).toNat = 64 from rfl]
    omega

private theorem observed (facts : Matches k n) (hit : bit (reverseMask f m (n % 64)) i) : bit (shifts f m k) i := by
  rw [formula]
  split
  · rename_i one
    rwa [←exact_of_eq facts one]
  · exact (merged _ 0).mpr (.inr ⟨_,range facts,by simpa only [UInt64.ofNat_toNat]⟩)

theorem Agrees.shiftLeft (facts : Matches k n) (h : Agrees (shifts .shl need k) a b) (amt : Agrees 63 n p) :
    Agrees need (IR.Bin.shl.eval a n) (IR.Bin.shl.eval b p) := by
  change Agrees need (a <<< (n%64)) (b <<< (p%64))
  rw [←amt.counts]
  exact Agrees.left (agrees fun _ bit_ => h.at (observed facts bit_))

theorem Agrees.shiftRight (facts : Matches k n) (h : Agrees (shifts .shr need k) a b) (amt : Agrees 63 n p) :
    Agrees need (IR.Bin.shr.eval a n) (IR.Bin.shr.eval b p) := by
  change Agrees need (a >>> (n%64)) (b >>> (p%64))
  rw [←amt.counts]
  exact Agrees.right (agrees fun _ bit_ => h.at (observed facts bit_))

end ViveProofs.Optimization.BitDemand
