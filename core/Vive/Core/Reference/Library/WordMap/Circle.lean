-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Placement

/-! A vacancy cuts a circular probe chain into a line. Rotating every
    position by the same origin preserves its forward distance. The
    deletion proof uses this order to track the single moving vacancy. -/
namespace Vive.Core.Reference.Library.WordMap

theorem next_lt (lt : i < n) : next n i < n := by unfold next; split <;> omega

theorem ranked_next (a : b < n) (lt : i < n) :
    distance n b (next n i) = next n (distance n b i) := by
  unfold next distance
  split <;> split <;> split <;> split <;> omega

@[simp] theorem distance_self (n i) : distance n i i = 0 := by simp [distance]

theorem rank_inj (a : b < n) (iok : i < n) (jok : j < n) (eq : distance n b i = distance n b j) : i = j := by
  rw [←after_distance a iok,eq,after_distance a jok]

theorem before_end (a : b < n) (iok : i < n) (ne : next n i ≠ b) :
    distance n b (next n i) = distance n b i + 1 := by
  have eq := ranked_next a iok
  by_cases end_ : distance n b i + 1 = n
  · have e : next n (distance n b i) = 0 := if_pos end_
    rw [e,←distance_self n b] at eq
    exact (ne (rank_inj a (next_lt iok) a eq)).elim
  · exact eq.trans (if_neg end_)

theorem lower (a : b < n) (iok : i < n) (go : distance n b i+1 < n) :
    distance n b (next n i) = distance n b i+1 := (ranked_next a iok).trans (if_neg (by omega))

theorem rotate (a : b < n) (h : i < n) (k : j < n) :
    distance n i j = distance n (distance n b i) (distance n b j) := by
  unfold distance
  split <;> split <;> split <;> split <;> omega

private theorem ascending (a : i < n) (nz : j ≠ 0)
    (h : ¬distance n i 0 < distance n i j) : i ≤ j := by
  unfold distance at h
  split at h <;> split at h <;> omega

theorem cut (a : b < n) (h : i < n) (k : j < n) (ne : j ≠ b)
    (barrier : ¬distance n i b < distance n i j) : distance n b i ≤ distance n b j := by
  have nz : distance n b j ≠ 0 := fun e => ne (rank_inj a k a (e.trans (distance_self ..).symm))
  rw [rotate a h a,rotate a h k,distance_self] at barrier
  exact ascending (distance_lt a h) nz barrier

private theorem segment (ha : h ≤ i) (last : i < n) :
    distance n h j < distance n h i ↔ h ≤ j ∧ j < i := by
  unfold distance; rw [if_pos ha]
  split <;> omega

theorem interval (a : b < n) (ok : h < n) (last : i < n) (middle : j < n)
    (order : distance n b h ≤ distance n b i) :
    distance n h j < distance n h i ↔ distance n b h ≤ distance n b j ∧ distance n b j < distance n b i := by
  rw [rotate a ok middle,rotate a ok last]
  exact segment order (distance_lt a last)

private theorem modular {base m n : Nat} (aligned : n ∣ base) (low : m < n) : (base+m) % n = m := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd aligned,Nat.mod_eq_of_lt low,Nat.zero_add,Nat.mod_eq_of_lt low]

/-- The two unsigned masked subtractions in the close loop are exactly
    the natural circular distances to the hole and the scanned resident. -/
theorem distance_op (ok : Layout n) (a : i < n) (b : j < n) :
    ((j.toUInt64 - i.toUInt64) &&& mask n) = (distance n i j).toUInt64 := by
  rcases ok with e | ⟨p,pow_,large,fit⟩
  · omega
  have lt : p < 64 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (pow_ ▸ fit)
  have divisor : n ∣ 2^64 := by rw [pow_]; exact Nat.pow_dvd_pow _ (Nat.le_of_lt lt)
  have dec : (mask n).toNat = n-1 := by
    rw [show mask n = (n-1).toUInt64 from (UInt64.ofNat_sub (show 1 ≤ n by omega)).symm,
      UInt64.toNat_ofNat_of_lt' (show n-1 < 2^64 by omega)]
  have len := distance_lt a b
  have band (x : Nat) : x &&& (n-1) = x % n := by rw [pow_,Nat.and_two_pow_sub_one_eq_mod]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,dec,band,UInt64.toNat_sub,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans a fit),
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans b fit),UInt64.toNat_ofNat_of_lt' (Nat.lt_trans len fit),
    Nat.mod_mod_of_dvd _ divisor]
  unfold distance
  split
  · rw [show 2^64 - i + j = 2^64 + (j-i) by omega]
    exact modular divisor (by omega)
  · rw [show 2^64 - i + j = (2^64-n) + (n+j-i) by omega]
    exact modular (Nat.dvd_sub divisor (Nat.dvd_refl n)) (by omega)

end Vive.Core.Reference.Library.WordMap
