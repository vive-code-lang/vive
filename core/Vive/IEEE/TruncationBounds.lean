-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Integer

namespace Vive.IEEE

/-- Removing the sign leaves an ordered encoding. A finite significand has
    at most one leading bit beyond the stored fraction. -/
theorem truncMagnitude_lt (p : Precision) (bits : Raw p) (k : Nat) (hk : k ≤ 63)
    (small : bits.toNat % 2^(p.width-1) < p.integerLimit k) :
    ∃ m e, decode p bits = .finite (decide (2^(p.width-1) ≤ bits.toNat)) m e ∧
      (m <<< e.toNat) >>> (-e).toNat < 2^k := by
  have format : 0 < p.unit ∧ 1 < p.bias ∧ p.bias.toNat + 63 ≤ p.special := by cases p <;> decide
  obtain ⟨pos, bias, special⟩ := format
  let exp := bits.toNat / p.unit % 2^p.exponentBits
  have top : exp < p.bias.toNat + k := by
    have h := (Nat.div_lt_iff_lt_mul pos).mpr small
    change bits.toNat % 2^(p.width-1) / p.unit < p.bias.toNat + k at h
    cases p <;> simp [exp,Precision.width,Precision.unit,Precision.exponentBits,Precision.fractionBits] at h ⊢ <;> omega
  have frac := Nat.mod_lt bits.toNat pos
  have decoded : ∃ m e, decode p bits = .finite (decide (2^(p.width-1) ≤ bits.toNat)) m e ∧
      m < 2 * p.unit ∧ p.fractionBits + 1 + e.toNat ≤ k + (-e).toNat := by
    have finite : exp ≠ p.special := by omega
    unfold decode
    dsimp only
    simp only [show bits.toNat / p.unit % 2^p.exponentBits = exp from rfl,
      beq_iff_eq, finite, ↓reduceIte]
    rw [show Int.ofNat exp = (exp : Int) from rfl]
    split <;> refine ⟨_, _, rfl, by omega, by omega⟩
  obtain ⟨m,e,eq,mantissa,scale⟩ := decoded
  refine ⟨m,e,eq,?_⟩
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.shiftLeft_eq]
  calc
    m * 2^e.toNat < (2 * p.unit) * 2^e.toNat := Nat.mul_lt_mul_of_pos_right mantissa (Nat.two_pow_pos _)
    _ = 2^(p.fractionBits + 1 + e.toNat) := by simp [Precision.unit, Nat.pow_add, Nat.mul_comm]
    _ ≤ 2^(k + (-e).toNat) := Nat.pow_le_pow_right (by decide) scale
    _ = _ := Nat.pow_add ..

namespace Ambient

/-- All integer destinations with enough magnitude bits give the same result. -/
theorem truncate_nonnegative (p : Precision) (bits : Raw p) (k : Nat) (hk : k ≤ 63)
    (small : bits.toNat < p.integerLimit k) :
    ∃ m e, decode p bits = .finite false m e ∧
      let q := whole m e
      q < 2^k ∧ ∀ kind : IntKind, k ≤ kind.power → truncate? p kind bits = some q.toUInt64 := by
  obtain ⟨m,e,decoded,lt⟩ := truncMagnitude_lt p bits k hk
    (Nat.lt_of_le_of_lt (Nat.mod_le ..) small)
  have bound : p.integerLimit k ≤ p.integerLimit 63 :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left hk _)
  have pos : ¬2^(p.width-1) ≤ bits.toNat :=
    Nat.not_le.mpr (Nat.lt_of_lt_of_le small (Nat.le_trans bound (by cases p <;> decide)))
  simp only [pos,decide_false] at decoded
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq] at lt
  refine ⟨m,e,decoded,lt,?_⟩
  intro kind fits
  have room : whole m e < 2^kind.power := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) fits)
  have valid : kind.contains (whole m e) := by
    have limit : (whole m e : Int) < 2^kind.power := by exact_mod_cast room
    unfold IntKind.contains
    split <;> omega
  simp [truncate?,decoded,integral,valid,wire,← UInt64.toNat_inj,BitVec.toNat_ofInt]
  rfl

/-- A signed guard may also admit the exact negative endpoint. -/
theorem truncate_signed (p : Precision) (bits : Raw p) (kind : IntKind) (hs : kind.signed)
    (small : bits.toNat % 2^(p.width-1) < p.integerLimit kind.power ∨
      bits.toNat = 2^(p.width-1) + p.integerLimit kind.power) :
    ∃ z, integral (decode p bits) = some z ∧ kind.contains z ∧ truncate? p kind bits = some (wire z) := by
  suffices ∃ z, integral (decode p bits) = some z ∧ kind.contains z by
    obtain ⟨z,eq,valid⟩ := this
    exact ⟨z,eq,valid,by simp [truncate?,eq,valid]⟩
  rcases small with small | endpoint
  · have hk : kind.power ≤ 63 := by cases kind <;> first | contradiction | decide
    obtain ⟨m,e,decoded,lt⟩ := truncMagnitude_lt p bits kind.power hk small
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq] at lt
    change whole m e < 2^kind.power at lt
    rw [decoded,integral]
    refine ⟨_,rfl,?_⟩
    simp only [IntKind.contains,hs,↓reduceIte]
    have limit : (whole m e : Int) < 2^kind.power := by exact_mod_cast lt
    split <;> omega
  · have eq : bits = BitVec.ofNat p.width (2^(p.width-1) + p.integerLimit kind.power) := by
      rw [← endpoint]; simp
    rw [eq]
    refine ⟨-(2^kind.power),?_⟩
    cases kind <;> try contradiction
    all_goals cases p <;> decide

end Ambient

/-- A proved sign extension discharges the same check as the modular offset test. -/
theorem signed32_offset_of_extended (w : UInt64)
    (eq : (w.toBitVec.setWidth 32).signExtend 64 = w.toBitVec) :
    (w.toNat + 2^31) % 2^64 < 2^32 := by
  have value := congrArg BitVec.toNat eq
  simp only [BitVec.signExtend,BitVec.toNat_ofInt,UInt64.toNat_toBitVec,BitVec.toInt] at value
  have := (w.toBitVec.setWidth 32).isLt
  omega

theorem fromInt32_signed (p : Precision) (w : UInt64)
    (fit : (w.toNat + 2^31) % 2^64 < 2^32) :
    let z := (w.toBitVec.setWidth 32).toInt
    fromInt32? p true w = some (pack p (z < 0) z.natAbs 1 0) := by
  let z := w.toBitVec.setWidth 32
  have eq : w.toBitVec.toInt = z.toInt := by
    have := w.toNat_lt
    simp only [z,BitVec.toInt,BitVec.toNat_setWidth,UInt64.toNat_toBitVec]
    omega
  have valid : fitsInt32 true z.toInt := by
    have := z.isLt
    simp only [fitsInt32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, BitVec.toInt]
    constructor <;> omega
  simp only [fromInt32?,guard,eq,valid,ite_true]; rfl

theorem fromInt32_unsigned (p : Precision) (w : UInt64) (fit : w.toNat < 2^32) :
    fromInt32? p false w = some (ofWord p w) := by
  have eq : w.toBitVec.toInt = (w.toNat : Int) := by
    simp [BitVec.toInt, UInt64.toNat_toBitVec]; omega
  have valid : fitsInt32 false (w.toNat : Int) := by simp [fitsInt32]; omega
  simp [fromInt32?,guard,eq,valid,ofWord,show ¬ (w.toNat : Int) < 0 by omega]

theorem ofWord_upper (p : Precision) (x : UInt64) {bits : Nat} (limit : bits ≤ 64)
    (small : x.toNat < 2^bits) : (ofWord p x).toNat ≤ p.integerLimit bits := by
  -- The final fraction after rounding fits one unit when the input is an integer.
  have known : 0 < p.unit ∧ 0 ≤ p.bias := by cases p <;> decide
  obtain ⟨pos, bpos⟩ := known
  by_cases h : x.toNat = 0
  · simp only [ofWord,pack,h,beq_self_eq_true,↓reduceIte]
    have z : (zero p false).toNat = 0 := by cases p <;> decide
    rw [z]; exact Nat.zero_le _
  have top := (Nat.log2_lt h).mp (Nat.lt_succ_self x.toNat.log2)
  have base := (Nat.le_log2 h).mp (Nat.le_refl x.toNat.log2)
  have reaching : logRatio x.toNat 1 = x.toNat.log2 := by
    simp [logRatio,base,show Nat.log2 1 = 0 from @Nat.log2_two_pow 0]
  let k := x.toNat.log2
  have eb : max (1-p.bias) (logRatio x.toNat 1 + 0) = (k:Int) := by
    have large : 1 ≤ p.bias := by cases p <;> decide
    rw [reaching]; simp [k]; omega
  let shift : Int := (p.fractionBits:Int) - (k:Int)
  have scale : 0 - (k:Int) + p.fractionBits = shift := by omega
  have exp : k+1 + (max shift 0).toNat = p.fractionBits+1 + (max (-shift) 0).toNat := by omega
  have rounded : nearestEven x.toNat 1 shift ≤ 2*p.unit := by
    have divb : x.toNat * 2^(max shift 0).toNat / (1 * 2^(max (-shift) 0).toNat) < 2*p.unit := by
      rw [Nat.one_mul, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      calc
        x.toNat * 2^(max shift 0).toNat < 2^(k+1) * 2^(max shift 0).toNat := Nat.mul_lt_mul_of_pos_right top (Nat.two_pow_pos _)
        _ = 2*p.unit * 2^(max (-shift) 0).toNat := by rw [←Nat.pow_add,exp,Nat.pow_add,Nat.pow_succ]; simp [Precision.unit,Nat.mul_comm]
    unfold nearestEven
    dsimp only
    split <;> omega
  have ksmall : k < bits := (Nat.log2_lt h).2 small
  have ebound : ¬p.bias < (k:Int)+1 := by
    have : 64 ≤ p.bias := by cases p <;> decide
    omega
  have baseLim (n : Nat) (fit : n < p.unit) :
      (BitVec.ofNat p.width (0 + ((k:Int)+p.bias).toNat * p.unit + n)).toNat ≤ p.integerLimit bits := by
    cases p <;> simp [Precision.integerLimit,Precision.width,Precision.unit,
      Precision.fractionBits,Precision.bias,Precision.exponentBits] at fit ⊢ <;> omega
  have subLim (n : Nat) (fit : n < p.unit) : (BitVec.ofNat p.width (0 + 0 * p.unit + n)).toNat ≤ p.integerLimit bits := by
    cases p <;> simp [Precision.integerLimit,Precision.width,Precision.unit,
      Precision.fractionBits,Precision.bias,Precision.exponentBits] at fit ⊢ <;> omega
  have carryLim : (BitVec.ofNat p.width (0 + ((k:Int)+1+p.bias).toNat * p.unit + 0)).toNat ≤ p.integerLimit bits := by
    cases p <;> simp [Precision.integerLimit,Precision.width,Precision.unit,
      Precision.fractionBits,Precision.bias,Precision.exponentBits] <;> omega
  have noInf : ¬p.bias < (k:Int) := by omega
  simp only [ofWord,pack,eb,scale,beq_iff_eq,h,noInf,↓reduceIte]
  split
  · apply subLim; assumption
  split
  · have eq : nearestEven x.toNat 1 shift / 2 - p.unit = 0 := by omega
    rw [eq]
    exact carryLim
  · apply baseLim
    omega

theorem fromInt32_upper (p : Precision) (x : UInt64) {bits : Raw p} (got : fromInt32? p false x = some bits) :
    bits.toNat ≤ p.integerLimit 32 := by
  have small : x.toNat < 2^32 := by
    have valid : fitsInt32 false x.toBitVec.toInt = true := by
      by_cases h : fitsInt32 false x.toBitVec.toInt = true
      · exact h
      · simp [fromInt32?,guard,h] at got; cases got
    have top := x.toNat_lt
    simp [fitsInt32,BitVec.toInt,UInt64.toNat_toBitVec] at valid
    split at valid <;> omega
  rw [fromInt32_unsigned p x small] at got
  cases got
  exact ofWord_upper p x (by decide) small

theorem truncInt32_result (p : Precision) (bits : Raw p)
    (got : truncInt32? p signed bits = some w) :
    ∃ z, fitsInt32 signed z = true ∧ w.toBitVec = BitVec.ofInt 64 z := by
  cases eq : decode p bits <;> simp only [truncInt32?,eq] at got <;> try contradiction
  rename_i negative m e
  let q := (m <<< e.toNat) >>> (-e).toNat
  let z : Int := if negative then -(q : Int) else q
  change (guard (fitsInt32 signed z = true) >>= fun _ => some (UInt64.ofBitVec (BitVec.ofInt 64 z))) = some w at got
  by_cases valid : fitsInt32 signed z = true
  · simp [guard,valid] at got; subst w; exact ⟨z,valid,rfl⟩
  · simp [guard,valid] at got; contradiction

/-- A sufficient guard for native casts. Other inputs, including valid negative
    fractions for unsigned truncation, go through the full check. -/
theorem truncInt32_admitted (p : Precision) (bits : Raw p) (signed : Bool)
    (ok : if signed then bits.toNat % 2^(p.width-1) < p.integerLimit 31 ∨
        bits.toNat = 2^(p.width-1) + p.integerLimit 31 else bits.toNat < p.integerLimit 32) :
    (truncInt32? p signed bits).isSome := by
  cases signed with
  | false =>
    have pos : ¬ 2^(p.width-1) ≤ bits.toNat :=
      Nat.not_le.mpr (Nat.lt_of_lt_of_le ok (by cases p <;> decide))
    obtain ⟨m,e,decoded,bound⟩ := truncMagnitude_lt p bits 32 (by decide)
      (Nat.lt_of_le_of_lt (Nat.mod_le ..) ok)
    have valid : fitsInt32 false (↑((m <<< e.toNat) >>> (-e).toNat)) := by simp [fitsInt32]; omega
    simp [truncInt32?,decoded,pos,guard,valid]
  | true =>
    rcases ok with small|endpoint
    · obtain ⟨m,e,decoded,bound⟩ := truncMagnitude_lt p bits 31 (by decide) small
      let q := (m <<< e.toNat) >>> (-e).toNat
      change q < 2^31 at bound
      have valid : fitsInt32 true (if 2^(p.width-1) ≤ bits.toNat then -(q : Int) else q) := by
        generalize q = n at bound ⊢
        simp only [fitsInt32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        constructor <;> omega
      simp [truncInt32?,decoded,guard,q] at valid ⊢
      simp [valid]
    · have exactBits : bits = BitVec.ofNat p.width (2^(p.width-1) + p.integerLimit 31) := by
        rw [← endpoint]; simp
      rw [exactBits]
      cases p <;> decide

end Vive.IEEE
