-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Integer
import ViveProofs.Arithmetic.Ambient.Rounding

/-!
# Exact truncation thresholds

For a positive integer threshold, start at the largest power of two
at or below it. Round the remaining distance up to a whole number
of IEEE encoding steps. This gives the first magnitude whose integer
part reaches the threshold. For an inclusive bound of 2^k, the
threshold is 2^k + 1.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient Floating

def magnitude (p : Precision) (v : Fields) := v.exponent * p.unit + v.fraction

def limit (p : Precision) (k : Nat) (inclusive : Bool) :=
  p.integerLimit k + if inclusive then 2 ^ (p.fractionBits - k) else 0

def endPoint (k : Nat) (inclusive : Bool) := 2 ^ k + if inclusive then 1 else 0

private theorem bias_bound (p : Precision) : 1 < p.bias ∧ p.bias.toNat + 64 < p.special :=
  by cases p <;> decide

private theorem whole_below (h : Valid p v) (lt : v.exponent < p.bias.toNat + k) :
    whole (significand p v) (scale p v) < 2 ^ k := by
  let m := significand p v
  let e := scale p v
  have := (bias_bound p).1
  have frac := h.2
  have bound : m < 2 * p.unit := by unfold m significand; split <;> omega
  have shift : p.fractionBits + 1 + e.toNat ≤ k + (-e).toNat := by
    unfold e scale
    change p.fractionBits + 1 + ((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits).toNat ≤
      k + (-((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits)).toNat
    omega
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  calc
    m * 2 ^ e.toNat < (2 * p.unit) * 2 ^ e.toNat := Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos _)
    _ = 2 ^ (p.fractionBits + 1 + e.toNat) := by simp [Precision.unit, Nat.pow_add, Nat.mul_comm]
    _ ≤ 2 ^ (k + (-e).toNat) := Nat.pow_le_pow_right (by decide) shift
    _ = _ := Nat.pow_add ..

private theorem whole_above (lt : p.bias.toNat + k < v.exponent) :
    2 ^ (k+1) ≤ whole (significand p v) (scale p v) := by
  let m := significand p v
  let e := scale p v
  have lead : p.unit ≤ m := by simp [m, significand, show v.exponent ≠ 0 by omega]
  have shift : k+1 + (-e).toNat ≤ p.fractionBits + e.toNat := by
    unfold e scale
    change k+1 + (-((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits)).toNat ≤
      p.fractionBits + ((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits).toNat
    omega
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  calc
    2 ^ (k+1) * 2 ^ (-e).toNat = 2 ^ (k+1 + (-e).toNat) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ (p.fractionBits + e.toNat) := Nat.pow_le_pow_right (by decide) shift
    _ = p.unit * 2 ^ e.toNat := Nat.pow_add ..
    _ ≤ m * 2 ^ e.toNat := Nat.mul_le_mul_right _ lead

private theorem whole_edge (eq : v.exponent = p.bias.toNat + k) :
    whole (significand p v) (scale p v) =
      2 ^ k + v.fraction * 2 ^ (k - p.fractionBits) / 2 ^ (p.fractionBits - k) := by
  let f := p.fractionBits
  have := (bias_bound p).1
  have norm : scale p v = (k : Int) - f := by
    change (↑(max 1 v.exponent) : Int) - p.bias - f = _
    omega
  have times : p.unit * 2 ^ (k-f) = 2 ^ k * 2 ^ (f-k) := by
    change 2 ^ f * _ = _
    rw [← Nat.pow_add, ← Nat.pow_add, show f + (k-f) = k + (f-k) by omega]
  simp only [whole, significand, if_neg (show v.exponent ≠ 0 by omega), norm,
    show ((k : Int) - f).toNat = k-f by omega,
    show (-((k : Int) - f)).toNat = f-k by omega, Nat.add_mul, times]
  rw [Nat.mul_comm (2^k), Nat.mul_add_div (Nat.two_pow_pos _)]

private theorem step_lt (p : Precision) (k n r : Nat) :
    r < p.integerStep k n ↔ r * 2^(k-p.fractionBits) / 2^(p.fractionBits-k) < n := by
  unfold Precision.integerStep
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.lt_div_iff_mul_lt (Nat.two_pow_pos _),
    Nat.add_sub_cancel]

private theorem step_le (p : Precision) (h : n ≤ 2^k) : p.integerStep k n ≤ p.unit := by
  apply Nat.le_of_not_gt
  change ¬p.unit < p.integerStep k n
  rw [step_lt, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have le := Nat.mul_le_mul_right (2^(p.fractionBits-k)) h
  unfold Precision.unit
  rw [←Nat.pow_add, show p.fractionBits + (k-p.fractionBits) = k + (p.fractionBits-k) by omega,
    Nat.pow_add]
  omega

private theorem below_step (h : Valid p v) (edge : n ≤ 2^k) :
    magnitude p v < p.integerLimit k + p.integerStep k n ↔
      whole (significand p v) (scale p v) < 2^k + n := by
  unfold magnitude Precision.integerLimit
  rcases Nat.lt_trichotomy v.exponent (p.bias.toNat + k) with lo | eq | hi
  · have := whole_below h lo
    have bound := Nat.mul_le_mul_right p.unit lo
    rw [Nat.succ_mul] at bound
    have := h.2
    omega
  · rw [whole_edge eq, eq, Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left, step_lt]
  · have ge := whole_above hi
    have bound := Nat.mul_le_mul_right p.unit hi
    rw [Nat.succ_mul] at bound
    rw [Nat.pow_succ] at ge
    have := step_le p edge
    omega

theorem magnitude_cut (h : Valid p v) (n : Nat) :
    magnitude p v < p.integerCut n ↔ whole (significand p v) (scale p v) < n := by
  by_cases zero : n = 0
  · simp [Precision.integerCut,zero]
  have lo := Nat.log2_self_le zero
  have hi := Nat.lt_log2_self (n:=n)
  rw [Nat.pow_succ] at hi
  rw [Precision.integerCut,if_neg zero,below_step h (show n-2^n.log2 ≤ 2^n.log2 by omega),
    Nat.add_sub_of_le lo]

private theorem unit_step (p : Precision) (k : Nat) (inc : Bool) :
    p.integerStep k (if inc then 1 else 0) = if inc then 2^(p.fractionBits-k) else 0 := by
  unfold Precision.integerStep
  cases inc
  · simp; exact Nat.div_eq_of_lt (by have := Nat.two_pow_pos (k-p.fractionBits); omega)
  by_cases h : k ≤ p.fractionBits
  · simp [show k-p.fractionBits = 0 by omega]
  · have pos := Nat.two_pow_pos (k-p.fractionBits)
    simp [show p.fractionBits-k = 0 by omega, Nat.add_sub_of_le pos,Nat.div_self pos]

theorem magnitude_iff (h : Valid p v) (k : Nat) (inclusive : Bool) :
    magnitude p v < limit p k inclusive ↔ whole (significand p v) (scale p v) < endPoint k inclusive := by
  rw [limit,endPoint,←unit_step]
  apply below_step h
  have := Nat.two_pow_pos k
  split <;> omega

theorem cut_le_special (p : Precision) (bound : n ≤ 2^64) :
    p.integerCut n ≤ p.special * p.unit := by
  by_cases zero : n = 0
  · simp [Precision.integerCut,zero]
  have hk : n.log2 < 65 := (Nat.log2_lt zero).mpr (by omega)
  have hi := Nat.lt_log2_self (n:=n)
  rw [Nat.pow_succ] at hi
  have offset := step_le p (show n-2^n.log2 ≤ 2^n.log2 by omega)
  have top := (bias_bound p).2
  have next := Nat.mul_le_mul_right p.unit (show (p.bias.toNat + n.log2)+1 ≤ p.special by omega)
  rw [Nat.succ_mul] at next
  simp only [Precision.integerCut,if_neg zero,Precision.integerLimit]
  omega

theorem limit_le_special (p : Precision) (hk : k ≤ 64) (inclusive : Bool) :
    limit p k inclusive ≤ p.special * p.unit := by
  have top := (bias_bound p).2
  have next := Nat.mul_le_mul_right p.unit (show (p.bias.toNat + k)+1 ≤ p.special by omega)
  rw [Nat.succ_mul] at next
  have extra : 2 ^ (p.fractionBits-k) ≤ p.unit :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  unfold limit Precision.integerLimit
  split <;> omega

theorem magnitude_finite (hk : k ≤ 64) (lt : magnitude p v < limit p k inclusive) :
    v.exponent < p.special := by
  have top := limit_le_special p hk inclusive
  unfold magnitude at lt
  exact Nat.lt_of_mul_lt_mul_right (show v.exponent * p.unit < p.special * p.unit by omega)

theorem magnitude_sign (h : Valid p v) : magnitude p v < signWeight p := by
  obtain ⟨exp, frac⟩ := h
  have top := Nat.mul_le_mul_right p.unit exp
  have width : p.special * p.unit + p.unit = signWeight p := by cases p <;> decide
  unfold magnitude
  omega

theorem limit_sign (p : Precision) (hk : k ≤ 64) (inclusive : Bool) : limit p k inclusive ≤ signWeight p :=
  Nat.le_trans (limit_le_special p hk inclusive) (by cases p <;> decide)

theorem power_fits (k : IntKind) : k.power ≤ 64 := by cases k <;> decide

def bound (k : IntKind) (negative : Bool) := if negative && !k.signed then 0 else k.power

theorem bound_fits (k : IntKind) (s : Bool) : bound k s ≤ 64 := by
  unfold bound
  split
  · decide
  · exact power_fits k

theorem contains_iff (k : IntKind) (s : Bool) (n : Nat) :
    k.contains (if s then -(n : Int) else n) ↔ n < endPoint (bound k s) (s && k.signed) := by
  cases k <;> cases s <;> simp [IntKind.contains, IntKind.signed, IntKind.power, bound, endPoint] <;> omega

theorem finite_iff (h : Valid p v) (k : IntKind) :
    magnitude p v < limit p (bound k v.negative) (v.negative && k.signed) ↔
      ∃ z, integral (value p v) = some z ∧ k.contains z := by
  by_cases e : v.exponent < p.special
  · simp only [value, e, ↓reduceIte, integral, Option.some.injEq]
    rw [magnitude_iff h, ← contains_iff]
    simp
  · have hi : ¬ magnitude p v < limit p (bound k v.negative) (v.negative && k.signed) :=
      fun lt => e (magnitude_finite (bound_fits ..) lt)
    simp only [hi, value, e, ↓reduceIte]
    split <;> simp [integral]

/-- A representable magnitude bound below the destination limit admits truncation.
    A negative operand going to an unsigned destination must truncate to zero. -/
theorem truncate_of_bound (p : Precision) (bits : Raw p) (dst : IntKind) (fits : k < dst.power)
    (small : magnitude p (unpack p bits) ≤ p.integerLimit k)
    (sign : (unpack p bits).negative → dst.signed ∨ magnitude p (unpack p bits) < p.integerLimit 0) :
    ∃ z, integral (decode p bits) = some z ∧ z.natAbs ≤ 2^k ∧ dst.contains z ∧
      truncate? p dst bits = some (wire z) := by
  let v := unpack p bits
  have valid : Valid p v := unpack_valid p bits
  have top : magnitude p v < limit p k true :=
    Nat.lt_of_le_of_lt small (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  have finite := magnitude_finite (Nat.le_trans (Nat.le_of_lt fits) (power_fits dst)) top
  let q := whole (significand p v) (scale p v)
  have size : q ≤ 2^k := Nat.lt_succ_iff.mp ((magnitude_iff valid k true).mp top)
  have room : q < 2^dst.power := Nat.lt_of_le_of_lt size (Nat.pow_lt_pow_of_lt (by decide) fits)
  let z : Int := if v.negative then -(q : Int) else q
  have decoded : integral (decode p bits) = some z := by
    rw [decode_eq, value, if_pos finite, integral]
  have allowed : dst.contains z := by
    have cap : (q : Int) < 2^dst.power := by exact_mod_cast room
    unfold IntKind.contains z
    by_cases neg : v.negative
    · rcases sign neg with signed | tiny
      · simp only [signed,neg,↓reduceIte]; omega
      · have : q = 0 := Nat.lt_one_iff.mp ((magnitude_iff valid 0 false).mp (by simpa [limit] using tiny))
        omega
    · simp only [neg,Bool.false_eq_true,↓reduceIte]; omega
  exact ⟨z,decoded,by unfold z; split <;> simpa using size,allowed,by simp [truncate?,decoded,allowed]⟩

private theorem scaled_le (n d k : Nat) (t : Int) :
    n * 2^(-((k : Int)-t)).toNat ≤ d * 2^((k : Int)-t).toNat ↔
      n * 2^t.toNat ≤ d * 2^(-t).toNat * 2^k := by
  let h := min k t.toNat
  have a : (-((k : Int)-t)).toNat + h = t.toNat := by dsimp [h]; omega
  have b : ((k : Int)-t).toNat + h = (-t).toNat + k := by dsimp [h]; omega
  rw [← Nat.mul_le_mul_right_iff (Nat.two_pow_pos h)]
  simp only [Nat.mul_assoc, ← Nat.pow_add, a, b]

/-- Every rounding direction respects a representable power-of-two bound. -/
theorem Rounds.magnitude_le (r : Rounds p dir s n d t x) (den : 0 < d) (hk : k ≤ 64)
    (hi : n * 2^t.toNat ≤ d * 2^(-t).toNat * 2^k) :
    magnitude p (unpack p x) ≤ p.integerLimit k := by
  cases r with
  | zero =>
    have zero : magnitude p (unpack p (Vive.IEEE.zero p s)) = 0 := by cases p <;> cases s <;> decide
    rw [zero]; exact Nat.zero_le _
  | @positive e q v hn grid cell result =>
    have cap : 64 < p.bias := by cases p <;> decide
    have next : Below n d (((k+1 : Nat) : Int)-t) :=
      (below_scaled ..).mpr (Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_succ (by decide)) (Nat.mul_pos den (Nat.two_pow_pos _))))
    have top : e ≤ k := by
      rcases grid.2.1 with h | h
      · omega
      by_cases over : (k : Int) < e
      · exact (h (next.mono (by omega))).elim
      · omega
    have atTop (eq : e = k) : q ≤ p.unit := by
      apply Cell.le cell (Nat.mul_pos den (Nat.two_pow_pos _))
      apply (scaled_le n d p.fractionBits _).mp
      rw [show (p.fractionBits : Int) - gridShift p t e = (k : Int) - t by unfold gridShift; omega]
      exact (scaled_le n d k t).mpr hi
    have positive := unit_pos p
    have place : v.exponent < p.bias.toNat + k ∨ (v.exponent = p.bias.toNat + k ∧ v.fraction = 0) := by
      by_cases eq : e = k
      · have := atTop eq
        cases result <;> dsimp only <;> omega
      · cases result <;> dsimp only <;> omega
    have ok : v.exponent ≠ p.special := by have := special_bias p; omega
    rw [emit,clip,if_neg (fun h => ok h.2),unpack_encode result.valid]
    rcases place with low | ⟨eq,zero⟩
    · have frac := result.valid.2
      have up := Nat.mul_le_mul_right p.unit (Nat.succ_le_of_lt low)
      unfold magnitude Precision.integerLimit
      rw [Nat.succ_mul] at up
      omega
    · simp [magnitude, Precision.integerLimit, eq, zero]

end ViveProofs.Arithmetic.Ambient
