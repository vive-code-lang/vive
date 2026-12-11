-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE

/-! Signed rounding, nonfinite results and uniqueness of finite-input binary32 FMA folds. -/
namespace Vive.IEEE

open Precision (fields)

private theorem add_sign_bit (n x : Nat) :
    BitVec.ofNat (n+1) (2^n + x) = BitVec.ofNat (n+1) x ^^^ BitVec.ofNat (n+1) (2^n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lower | rfl
  · simp [hi, Nat.testBit_two_pow_add_gt lower, Nat.ne_of_gt lower]
  · simp [Nat.testBit_two_pow_add_eq]

private theorem fields_negative (p : Precision) (e m : Nat) :
    fields p true e m = negate p (fields p false e m) := by
  simp only [fields,negate,if_true,Bool.false_eq_true,if_false,Nat.zero_add,Nat.add_assoc]
  cases p
  · exact add_sign_bit 31 _
  · exact add_sign_bit 63 _

/-- Rounding the same magnitude at the other sign toggles the sign bit. -/
theorem pack_negative (p : Precision) (n d : Nat) (k : Int) :
    pack p true n d k = negate p (pack p false n d k) := by
  simp only [pack]
  repeat' split
  all_goals apply fields_negative

/-- A NaN or infinity in the exact IEEE execution. -/
def Nonfinite (p : Precision) (value : Raw p) := (decode p value).isFinite = false

private theorem nan_nonfinite (p : Precision) : Nonfinite p (quietNaN p) := by
  unfold Nonfinite
  cases p <;> decide

private theorem inf_nonfinite (p : Precision) (sign : Bool) : Nonfinite p (infinity p sign) := by
  unfold Nonfinite
  cases p <;> cases sign <;> decide

private theorem finish_nonfinite (h : n.isFinite = false) : Nonfinite p (finish p n) := by
  cases n with
  | finite => contradiction
  | infinity s => exact inf_nonfinite p s
  | nan => exact nan_nonfinite p

private theorem sum_nonfinite (x y : Number) (h : x.isFinite = false ∨ y.isFinite = false) :
    (sum x y).isFinite = false := by
  cases x with
  | finite => cases y <;> simp_all [Number.isFinite,sum,Number.invalid]
  | nan => cases y <;> rfl
  | infinity s =>
    cases y with
    | infinity t => cases s <;> cases t <;> rfl
    | finite | nan => rfl

private theorem product_nonfinite (x y : Number) (h : x.isFinite = false ∨ y.isFinite = false) :
    (product x y).isFinite = false := by
  cases x with
  | finite _ n _ => cases y <;> cases n <;> simp_all [Number.isFinite,product,Number.invalid]
  | nan => cases y <;> rfl
  | infinity s =>
    cases y with
    | finite _ n _ => cases n <;> rfl
    | infinity | nan => rfl

theorem add_nonfinite (h : Nonfinite p a ∨ Nonfinite p b) : Nonfinite p (add p a b) :=
  finish_nonfinite (sum_nonfinite _ _ h)

theorem mul_nonfinite (h : Nonfinite p a ∨ Nonfinite p b) : Nonfinite p (mul p a b) :=
  finish_nonfinite (product_nonfinite _ _ h)

theorem fma_nonfinite (h : Nonfinite p a ∨ Nonfinite p b ∨ Nonfinite p c) :
    Nonfinite p (fma p a b c) := by
  apply finish_nonfinite
  apply sum_nonfinite
  rcases h with left | middle | right
  · exact Or.inl (product_nonfinite _ _ (Or.inl left))
  · exact Or.inl (product_nonfinite _ _ (Or.inr middle))
  · exact Or.inr right

theorem sqrt_nonfinite (h : Nonfinite p a) : Nonfinite p (sqrt p a) := by
  unfold Nonfinite at h
  cases x : decode p a with
  | finite => simp [x,Number.isFinite] at h
  | nan => simpa [sqrt,x] using nan_nonfinite p
  | infinity s => cases s <;> simp [sqrt,x,inf_nonfinite,nan_nonfinite]

theorem div_nonfinite_left (h : Nonfinite p a) : Nonfinite p (div p a b) := by
  unfold Nonfinite at h
  cases x : decode p a with
  | finite => simp [x,Number.isFinite] at h
  | nan => cases y : decode p b <;> simp [div,x,y,nan_nonfinite]
  | infinity s => cases y : decode p b <;> simp [div,x,y,nan_nonfinite,inf_nonfinite]

private theorem logRatio_one {n : Nat} (nonzero : n ≠ 0) : logRatio n 1 = (n.log2 : Int) := by
  have one : (1 : Nat).log2 = 0 := by simp [Nat.log2]
  simp [logRatio, one, Nat.log2_self_le nonzero]

private theorem rounding_bound {n : Nat} {shift : Int}
    (limit : shift + (n.log2 : Int) ≤ 23) : nearestEven n 1 shift ≤ 2^24 := by
  let up := (max shift 0).toNat
  let down := (max (-shift) 0).toNat
  have powers : n.log2 + 1 + up ≤ 24 + down := by
    dsimp [up, down]; omega
  have smaller := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos up)
  rw [← Nat.pow_add] at smaller
  have top := Nat.lt_of_lt_of_le smaller (Nat.pow_le_pow_right (by decide : 0 < 2) powers)
  rw [Nat.pow_add] at top
  have q : (n * 2^up) / (2^down) < 2^24 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos down)).2 top
  unfold nearestEven
  dsimp [up, down] at q
  simp only [Nat.one_mul]
  split <;> omega

private theorem fields_regular (neg : Bool) {e frac : Nat} (he : e < 255) (hf : frac < 8388608) :
    (decode .binary32 (fields .binary32 neg e frac)).isNaN = false := by
  have regular (base : Nat) (hbase : base = 0 ∨ base = 2147483648) :
      ((base + e*8388608 + frac) % 4294967296 / 8388608) % 256 = e := by
    rcases hbase with rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega : _ < 4294967296)]
    · have q : (0 + e*8388608 + frac)/8388608 = e := by omega
      rw [q, Nat.mod_eq_of_lt (by omega)]
    · have q : (2147483648 + e*8388608 + frac)/8388608 = 256+e := by omega
      rw [q]; omega
  cases neg <;>
    simp only [fields, decode, Precision.width, Precision.exponentBits, Precision.fractionBits,
      Precision.unit, Precision.special, BitVec.toNat_ofNat, Bool.false_eq_true, ↓reduceIte, Nat.reducePow,
      Nat.reduceAdd, Nat.reduceSub, regular 0 (Or.inl rfl), regular 2147483648 (Or.inr rfl),
      show (e == 255) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rfl

private theorem infinite_regular (neg : Bool) :
    (decode .binary32 (infinity .binary32 neg)).isNaN = false := by
  cases neg <;> rfl

private theorem packed_regular (neg : Bool) (n : Nat) (scale : Int) :
    (decode .binary32 (pack .binary32 neg n 1 scale)).isNaN = false := by
  unfold pack
  split
  · cases neg <;> rfl
  rename_i hn
  have nz : n ≠ 0 := by simpa using hn
  rw [logRatio_one nz]
  let e := max (1-(Precision.binary32.bias)) ((n.log2 : Int) + scale)
  let rounded := nearestEven n 1 (scale - e + Precision.binary32.fractionBits)
  have bias : Precision.binary32.bias = 127 := rfl
  have bits : Precision.binary32.fractionBits = 23 := rfl
  have lo : -126 ≤ e := by dsimp [e]; rw [bias]; omega
  have hi : (n.log2 : Int) + scale ≤ e := Int.le_max_right ..
  have bound : rounded ≤ 16777216 := by
    change nearestEven n 1 (scale - e + 23) ≤ 2^24
    exact rounding_bound (by omega)
  let exponent := if 16777216 ≤ rounded then e+1 else e
  let significand := if 16777216 ≤ rounded then rounded/2 else rounded
  change (decode .binary32 (if 127 < e then infinity .binary32 neg
    else if rounded < 8388608 then fields .binary32 neg 0 rounded
    else if 127 < exponent then infinity .binary32 neg
    else fields .binary32 neg (exponent+127).toNat (significand-8388608))).isNaN = false
  by_cases overflow : 127 < e
  · rw [if_pos overflow]; exact infinite_regular neg
  rw [if_neg overflow]
  by_cases tiny : rounded < 8388608
  · rw [if_pos tiny]; exact fields_regular neg (by decide) tiny
  rw [if_neg tiny]
  by_cases finalOverflow : 127 < exponent
  · rw [if_pos finalOverflow]; exact infinite_regular neg
  rw [if_neg finalOverflow]
  apply fields_regular
  · omega
  · dsimp [significand]; split <;> omega

/-- Strict f32 FMA with two finite multiplicands and a non-NaN running sum
    cannot create a NaN. Overflow may leave a signed infinity in the sum. -/
theorem fma32_nonNaN (a b c : Raw .binary32)
    (left : (decode .binary32 a).isFinite = true) (right : (decode .binary32 b).isFinite = true)
    (acc : (decode .binary32 c).isNaN = false) :
    (decode .binary32 (fma .binary32 a b c)).isNaN = false := by
  unfold fma
  cases da : decode .binary32 a <;> simp [da, Number.isFinite] at left
  cases db : decode .binary32 b <;> simp [db, Number.isFinite] at right
  cases dc : decode .binary32 c
  · simp only [da, db, dc, product, sum, finish]
    apply packed_regular
  · simp only [da, db, dc, product, sum, finish]
    apply infinite_regular
  · simp [dc, Number.isNaN] at acc

/-- On this input class the reference admits exactly one bit pattern, even
    when the correctly rounded scalar operation overflows to infinity. -/
theorem fma32_unique (a b c actual : Raw .binary32)
    (left : (decode .binary32 a).isFinite = true) (right : (decode .binary32 b).isFinite = true)
    (acc : (decode .binary32 c).isNaN = false) (ok : agrees .binary32 (fma .binary32 a b c) actual = true) :
    actual = fma .binary32 a b c := by
  have regular := fma32_nonNaN a b c left right acc
  cases src : decode .binary32 (fma .binary32 a b c) <;> cases dst : decode .binary32 actual <;>
    simp [src, dst, Number.isNaN, agrees] at regular ok <;> exact ok.symm

/-- A checked block may keep a lane in a register over arbitrarily many
    successive groups. Its accumulation order remains the source order. -/
theorem finite_fma_fold32 (pairs : List (Raw .binary32 × Raw .binary32)) (initial : Raw .binary32)
    (inputs : ∀ v ∈ pairs, (decode .binary32 v.1).isFinite = true ∧ (decode .binary32 v.2).isFinite = true)
    (start : (decode .binary32 initial).isNaN = false) :
    (decode .binary32 (pairs.foldl (fun acc xy => fma .binary32 xy.1 xy.2 acc) initial)).isNaN = false := by
  induction pairs generalizing initial with
  | nil => exact start
  | cons pair tail ih =>
    obtain ⟨l,r⟩ := inputs pair (List.mem_cons_self ..)
    exact ih _ (fun v hv => inputs v (List.mem_cons_of_mem _ hv)) (fma32_nonNaN pair.1 pair.2 initial l r start)

end Vive.IEEE
