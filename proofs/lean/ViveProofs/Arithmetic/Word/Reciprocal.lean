-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Unsigned division by an invariant runtime divisor. The full word
uses one correction. A narrow dividend uses a normalized multiplier. -/
namespace ViveProofs.Arithmetic.Word.Reciprocal

/-- Truncating both products underestimates the quotient by at most one. -/
private theorem trial (b d n : Nat) (hn : n < b) (hd : 0 < d) :
    let h := n * ((b-1)/d) / b
    h*d ≤ n ∧ n < (h+2)*d := by
  let m := (b-1)/d
  let h := n*m/b
  have hb : 0 < b := by omega
  have rep : (b-1)%d+d*m = b-1 := Nat.mod_add_div (b-1) d
  have rem := Nat.mod_lt (b-1) hd
  have low : d*m ≤ b := by omega
  have high : b ≤ d*m+d := by omega
  have hi : h*b ≤ n*m := (Nat.le_div_iff_mul_le hb).1 (Nat.le_refl h)
  have next : n*m < (h+1)*b := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self h)
  change h*d ≤ n ∧ n < (h+2)*d
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := b) _ hb
    calc
      h*d*b = h*b*d := by ac_rfl
      _ ≤ n*m*d := Nat.mul_le_mul_right d hi
      _ = n*(d*m) := by ac_rfl
      _ ≤ n*b := Nat.mul_le_mul_left n low
  · apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      n*b ≤ n*(d*m+d) := Nat.mul_le_mul_left n high
      _ = n*m*d+n*d := by rw [Nat.mul_add]; ac_rfl
      _ < (h+1)*b*d+b*d := Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right next hd)
           (Nat.mul_lt_mul_of_pos_right hn hd)
      _ = (h+2)*d*b := by simp [Nat.add_mul, Nat.succ_mul]; ac_rfl

/-- The low product, subtraction and corrected outputs all fit in the input word. -/
theorem corrected (b d n : Nat) (hn : n < b) (hd : 0 < d) :
    let h := n * ((b-1)/d) / b
    let r := n-h*d
    let q' := if d ≤ r then h+1 else h
    let r' := if d ≤ r then r-d else r
    h*d ≤ n ∧ q' = n/d ∧ r' = n%d := by
  intro h r q' r'
  have bound : h*d ≤ n ∧ n < (h+2)*d := trial b d n hn hd
  have dh : (h+2)*d = h*d+d+d := by simp [Nat.add_mul,Nat.succ_mul]
  have hd' : (h+1)*d = h*d+d := by simp [Nat.add_mul]
  have small : r' < d := by dsimp only [r']; split <;> omega
  have sum : r'+q'*d = n := by dsimp only [q',r']; split <;> omega
  refine ⟨bound.1,?_,?_⟩
  · rw [←sum,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt small,Nat.zero_add]
  · rw [←sum,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

/-- A product in the interval between n and n+1, rescaled by cap/d, has
    the same quotient after dividing by cap. -/
private theorem same (cap d n v : Nat) (hd : 0 < d)
    (lo : n*cap ≤ v*d) (hi : v*d < (n+1)*cap) : v/cap = n/d := by
  let q := n/d
  have qn : q*d ≤ n := Nat.div_mul_le_self n d
  have nq : n < (q+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self q)
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right (c := d) _ hd
    calc
      q*cap*d = q*d*cap := by ac_rfl
      _ ≤ n*cap := Nat.mul_le_mul_right cap qn
      _ ≤ v*d := lo
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      v*d < (n+1)*cap := hi
      _ ≤ ((q+1)*d)*cap := Nat.mul_le_mul_right cap nq
      _ = (q+1)*cap*d := by ac_rfl

/-- Normalize the divisor to d ≤ l < 2d. One extra reciprocal bit
    selects rounding up, or down with the multiplier as a bias. The
    implementation can take l from the low divisor word even if d>w. -/
private theorem nearest (w l d cap n : Nat) (hn : n < w) (hd : 0 < d)
    (hl : 0 < l) (hlw : l ≤ w) (normal : d ≤ l ∧ l < 2*d ∨ w < d)
    (scale : w*l = 2*cap) :
    let key := (w*l-1)/d
    let m := (key+1)/2
    let bias := if key%2 = 0 then m else 0
    m < w ∧ n*m+bias < w*w ∧ (n*m+bias)/cap = n/d := by
  intro key m bias
  have hw : 0 < w := by omega
  have hc : 0 < w*l := Nat.mul_pos hw hl
  have low : key*d < w*l := Nat.lt_of_le_of_lt (Nat.div_mul_le_self (w*l-1) d) (by omega)
  have high : w*l ≤ (key+1)*d := by
    have h := (Nat.div_lt_iff_lt_mul hd).1 (show (w*l-1)/d < key+1 from Nat.lt_succ_self key)
    omega
  have two : 2*m ≤ key+1 := by omega
  have bigKey (big : w < d) : key < l := (Nat.div_lt_iff_lt_mul hd).2 (by
    have le : w*l ≤ l*d := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right l (Nat.le_of_lt big)
    omega)
  have narrow : m < w := by
    rcases normal with ⟨dl,ld⟩ | big
    · by_cases fail : m < w
      · exact fail
      have hw' : w*(l+1) ≤ w*(2*d) := Nat.mul_le_mul_left w ld
      have key' : (2*w)*d ≤ (key+1)*d := Nat.mul_le_mul_right d (by omega)
      have eq : w*(2*d) = (2*w)*d := by ac_rfl
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hw' key'
      omega
    · have := bigKey big
      omega
  have bound : n*m+bias ≤ w*m := by
    have mul : (n+1)*m ≤ w*m := Nat.mul_le_mul_right m hn
    have bias' : bias ≤ m := by simp only [bias]; split <;> omega
    rw [Nat.add_mul,Nat.one_mul] at mul
    omega
  refine ⟨narrow, Nat.lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_left narrow hw),?_⟩
  have cscale (k : Nat) : k*(w*l) = 2*(k*cap) := by rw [scale];ac_rfl
  rcases normal with ⟨dl,_⟩ | big
  · have upper : (n+1)*d ≤ w*l := Nat.le_trans (Nat.mul_le_mul_right d hn) (Nat.mul_le_mul_left w dl)
    have strict : n*d < w*l := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hd) upper
    by_cases down : key%2 = 0
    · have eq : key = 2*m := by omega
      have v : n*m+bias = (n+1)*m := by simp [bias,down,Nat.add_mul]
      rw [v]
      apply same _ _ _ _ hd
      · have h := Nat.mul_le_mul_left (n+1) high
        have right : (n+1)*((key+1)*d) = 2*((n+1)*m*d)+(n+1)*d := by rw [eq,Nat.add_mul (2*m) 1 d,Nat.one_mul,Nat.mul_add];ac_rfl
        rw [cscale,right,Nat.add_mul n 1 cap,Nat.one_mul] at h
        omega
      · have h := Nat.mul_lt_mul_of_pos_left low (Nat.succ_pos n)
        have left : (n+1)*(key*d) = 2*((n+1)*m*d) := by rw [eq];ac_rfl
        rw [left,cscale] at h
        exact Nat.lt_of_mul_lt_mul_left h
    · have eq : key+1 = 2*m := by omega
      simp only [bias,down,ite_false,Nat.add_zero]
      apply same _ _ _ _ hd
      · have h := Nat.mul_le_mul_left n high
        have right : n*((key+1)*d) = 2*(n*m*d) := by rw [eq];ac_rfl
        rw [right,cscale] at h
        omega
      · have h := Nat.mul_le_mul_left n (Nat.le_of_lt low)
        have more : n*(key*d)+n*d = 2*(n*m*d) := by
          calc
            n*(key*d)+n*d = n*((key+1)*d) := by simp [Nat.add_mul,Nat.mul_add]
            _ = 2*(n*m*d) := by rw [eq];ac_rfl
        rw [cscale] at h
        rw [Nat.add_mul n 1 cap,Nat.one_mul]
        omega
  · have k := bigKey big
    have fits : n*m+bias < cap := by
      by_cases down : key%2 = 0
      · have lt : w*(2*m) < w*l := Nat.mul_lt_mul_of_pos_left (show 2*m < l by omega) hw
        have eq : w*(2*m) = 2*(w*m) := by ac_rfl
        omega
      · have le : n*(2*m) ≤ n*l := Nat.mul_le_mul_left n (by omega)
        have lt : n*l < w*l := Nat.mul_lt_mul_of_pos_right hn hl
        have eq : n*(2*m) = 2*(n*m) := by ac_rfl
        simp only [bias,down,ite_false,Nat.add_zero]
        omega
    rw [Nat.div_eq_of_lt fits,Nat.div_eq_of_lt (Nat.lt_trans hn big)]

private theorem normKey (x z d : Nat) (hx : 0 < x) (hz : 0 < z) :
    (x*z-1)/d/z = (x-1)/d := by
  have prev : (x*z-1)/z = x-1 := by
    have h : (x-1)*z < x*z := Nat.mul_lt_mul_of_pos_right (by omega) hz
    have eq : x-1+1=x := by omega
    apply Nat.div_eq_of_lt_le (by omega)
    rw [eq]
    omega
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm d z, ←Nat.div_div_eq_div_mul, prev]

private def bitLength (n : Nat) := if n = 0 then 0 else n.log2+1

private theorem bitLength_range (n : Nat) (small : n < 2^32) :
    bitLength n ≤ 32 ∧ n < 2^(bitLength n) ∧ 2^(bitLength n) < 2*(n+1) := by
  by_cases h : n=0
  · simp [h,bitLength]
  simp only [bitLength,h,ite_false]
  have bounded := (Nat.log2_lt h).2 small
  have low := (Nat.le_log2 h).1 (Nat.le_refl n.log2)
  have high := (Nat.log2_lt h).1 (Nat.lt_succ_self n.log2)
  rw [Nat.pow_succ] at high ⊢
  omega

/-- The sentinel after the divisor's low dword gives 32 - bitLength zeros.
    Shifting the original reciprocal and the final product recovers the
    same normalized key and scale used in nearest. -/
theorem dword (n d : Nat) (hn : n < 2^32) (hd : 0 < d) :
    let zeros := 32 - bitLength ((d-1)%2^32)
    let key := ((2^64-1)/d)/2^zeros
    let factor := (key+1)/2
    let bias := if key%2 = 0 then factor else 0
    factor < 2^32 ∧ n*factor+bias < 2^64 ∧
      (n*factor+bias)/2^(63-zeros) = n/d := by
  let bits := bitLength ((d-1)%2^32)
  obtain ⟨hb, lower, upper⟩ := bitLength_range ((d-1)%2^32) (Nat.mod_lt _ (by decide))
  change bits ≤ 32 at hb
  let len := 2^bits
  change (d-1)%2^32 < len at lower
  change len < 2*((d-1)%2^32+1) at upper
  have hl : 0 < len := Nat.pow_pos (by decide)
  have hlw : len ≤ 2^32 := Nat.pow_le_pow_right (by decide) hb
  have hnorm : d ≤ len ∧ len < 2*d ∨ 2^32 < d := by
    by_cases h : 2^32 < d
    · exact .inr h
    simp only [Nat.mod_eq_of_lt (show d-1 < 2^32 by omega)] at lower upper
    omega
  let z := 32-bits
  have val : 32+bits+z = 64 := by omega
  have high : 2^32 * len * 2^z = 2^64 := by
    change 2^32 * 2^bits * 2^z = 2^64
    rw [←Nat.pow_add,←Nat.pow_add,val]
  have scale : 2^32*len = 2*2^(63-z) := by
    change 2^32 * 2^bits = 2*2^(63-z)
    rw [←Nat.pow_add,show 32+bits=(63-z)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have key : ((2^64-1)/d)/2^z = (2^32*len-1)/d := by
    rw [←high,normKey _ _ d (Nat.mul_pos (by decide) hl) (Nat.pow_pos (by decide))]
  change (let key := ((2^64-1)/d)/2^z
          let m := (key+1)/2
          let bias := if key%2 = 0 then m else 0
          m < 2^32 ∧ n*m+bias < 2^64 ∧ (n*m+bias)/2^(63-z) = n/d)
  rw [key]
  exact nearest (2^32) len d (2^(63-z)) n hn hd hl hlw hnorm scale

end ViveProofs.Arithmetic.Word.Reciprocal
