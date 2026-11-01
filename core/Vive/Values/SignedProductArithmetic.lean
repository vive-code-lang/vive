import Vive.Values.SignedProductPlan

namespace Vive.Values.SignedProduct

def Fits (x : Nat) := x < 32768 ∨ 2^64-32768 ≤ x

/-- This is the native operand expression. Flipping the halfword sign bit
    puts it in [0,65535], where conversion to int32 is always defined. -/
def operand (v : UInt64) : Int := (((v.toUInt16 ^^^ 32768).toNat : Nat) : Int) - 32768

def encode (x : Int) : UInt64 := UInt64.ofBitVec (BitVec.ofInt 64 x)

private theorem encode_nat (x : Int) : (encode x).toNat = (x % (2^64 : Int)).toNat := by
  exact BitVec.toNat_ofInt x

private theorem encode_written (x : Int) : (x % (2^64 : Int)).toNat.toUInt64 = encode x := by
  apply UInt64.toNat_inj.mp
  have bound := (encode x).toNat_lt
  rw [encode_nat] at bound ⊢
  exact Nat.mod_eq_of_lt bound

private theorem operand_eq (v : UInt64) :
    operand v = (((v.toNat+32768)%65536 : Nat) : Int) - 32768 := by
  have flip (w : UInt16) : w ^^^ 32768 = w + 32768 := by
    apply UInt16.toNat_inj.mp
    rw [UInt16.toNat_xor,UInt16.toNat_add]
    change w.toNat ^^^ 2^15 = (w.toNat+2^15) % 2^16
    rw [Nat.add_comm w.toNat]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_mod_two_pow]
    rcases Nat.lt_trichotomy i 15 with below | rfl | above
    · simp [show 15 ≠ i by omega,show i < 16 by omega,Nat.testBit_two_pow_add_gt below]
    · rw [Nat.testBit_two_pow_add_eq w.toNat 15]
      simp
    · have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ i by omega)))
      simp [zero,show 15 ≠ i by omega,show ¬ i < 16 by omega]
  rw [operand,flip,UInt16.toNat_add,UInt64.toNat_toUInt16]
  change (((v.toNat % 65536 + 32768) % 65536 : Nat) : Int) - 32768 = _
  rw [Nat.mod_add_mod]

theorem operand_bounds (v : UInt64) : -32768 ≤ operand v ∧ operand v < 32768 := by
  rw [operand_eq]
  have h := Nat.mod_lt (v.toNat+32768) (by decide : 0 < 65536)
  omega

theorem recover (x : UInt64) (fits : Fits x.toNat) : encode (operand x) = x := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat,operand_eq]
  have bound : x.toNat < 18446744073709551616 := x.toNat_lt
  rcases fits with small | large <;> omega

private theorem encoded_fits (lo : -32768 ≤ x) (hi : x < 32768) : Fits (encode x).toNat := by
  rw [encode_nat]
  unfold Fits
  by_cases neg : x < 0 <;> omega

private theorem shift_fits_aux (raw count : UInt64) (width : WordWidth) (bits : width = .u8 ∨ width = .u16) :
    Fits (width.signedShift raw count).toNat := by
  let modulus := 2^width.bits
  let v := raw.toNat % modulus
  let s : Int := if v < modulus/2 then (v : Int) else (v : Int) - (modulus : Int)
  let d : Int := ((2^(count.toNat % width.bits) : Nat) : Int)
  have hv : v < modulus := Nat.mod_lt _ (Nat.two_pow_pos _)
  have small : -32768 ≤ s ∧ s < 32768 := by
    rcases bits with rfl | rfl
    all_goals
      simp only [s,v,modulus,IR.WordWidth.bits] at hv ⊢
      split <;> omega
  have pos : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.two_pow_pos (count.toNat % width.bits)
  have one : 1 ≤ d := by omega
  change Fits ((s/d % (2^64 : Int)).toNat.toUInt64).toNat
  rw [encode_written]
  apply encoded_fits
  · apply (Int.le_ediv_iff_mul_le pos).2
    have h := Int.mul_le_mul_of_nonpos_left (by decide : (-32768 : Int) ≤ 0) one
    omega
  · apply (Int.ediv_lt_iff_lt_mul pos).2
    have h := Int.mul_le_mul_of_nonneg_left one (by decide : (0 : Int) ≤ 32768)
    omega

theorem shift8_fits (raw count : UInt64) : Fits (IR.WordWidth.u8.signedShift raw count).toNat :=
  shift_fits_aux raw count _ (.inl rfl)

theorem shift16_fits (raw count : UInt64) : Fits (IR.WordWidth.u16.signedShift raw count).toNat :=
  shift_fits_aux raw count _ (.inr rfl)

/-- The native signed multiplication stays in int32. Extending its result
    back to a word preserves all 64 bits of the Core multiplication. -/
theorem product (x y : UInt64) (left : Fits x.toNat) (right : Fits y.toNat) :
    let p := operand x * operand y
    (-2147483648 : Int) ≤ p ∧ p < 2147483648 ∧ encode p = (.mul : Bin).eval x y := by
  have xb := operand_bounds x
  have yb := operand_bounds y
  have yhi : operand y ≤ 32767 := by omega
  have bounds : -(2^31 : Int) ≤ operand x * operand y ∧ operand x * operand y < (2^31 : Int) := by
    by_cases sign : 0 ≤ operand x
    · have lo := Int.mul_le_mul_of_nonneg_left yb.1 sign
      have hi := Int.mul_le_mul_of_nonneg_left yhi sign
      omega
    · have neg : operand x ≤ 0 := by omega
      have hi := Int.mul_le_mul_of_nonpos_left neg yb.1
      have lo := Int.mul_le_mul_of_nonpos_left neg yhi
      omega
  refine ⟨bounds.1,bounds.2,?_⟩
  calc
    encode (operand x * operand y) = encode (operand x) * encode (operand y) := by
      apply congrArg UInt64.ofBitVec
      exact BitVec.ofInt_mul ..
    _ = (.mul : Bin).eval x y := by rw [recover x left,recover y right]; rfl

end Vive.Values.SignedProduct
