-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Packing
import Vive.Core.Reference.ObjectCodec.Numbers

namespace Vive.Core.Reference.ObjectCodec
/-- The canonical word for one semantic scalar. A signed word uses
    sign extension. Floating values preserve their complete bit patterns. -/
inductive Scalar : Ty → Value → UInt64 → Prop where
  | boolean (ok : b ≤ 1) : Scalar .boolean (.word b) b
  | fp (bits : IEEE.Raw p) : Scalar (.fp p) (.fp p bits) bits.toNat.toUInt64
  | int (type_ : t.intDomain? = some d) (min : d.rep.lower ≤ x) (max : x ≤ d.rep.upper) (domain : d.contains x) :
      Scalar t (integerValue d (intWord x)) (intWord x)

private theorem carrier {d : IntDomain} {x : Int} (lo : d.rep.lower ≤ x) (hi : x ≤ d.rep.upper) :
    Carrier (integerValue d (intWord x)) (intWord x) := by
  unfold integerValue
  split
  · rename_i byte
    have d8 : d = .octet := eq_of_beq byte
    rw [d8] at lo hi
    change 0 ≤ x at lo
    change x ≤ 255 at hi
    have c : Carrier (.octet (intWord x).toUInt8) (intWord x).toUInt8.toUInt64 := .octet
    rwa [octet x lo (by omega)] at c
  · exact .word

theorem Scalar.carrier (h : Scalar ty v raw) : Carrier v raw := by
  cases h with
  | boolean => exact .word
  | fp => exact .fp
  | int _ lo hi _ => exact ObjectCodec.carrier lo hi

private theorem integer_size {t : Ty} (kind : t.intDomain? = some d) : (ObjectShape.scalar t).layout.size = d.rep.bits / 8 := by
  rw [ObjectShape.layout.eq_def]
  cases t <;> try contradiction
  all_goals simp [kind]

private theorem logical {t : Ty} (kind : t.intDomain? = some d) : decode t raw =
    if d.contains (d.rep.decode raw) then some (integerValue d (intWord (d.rep.decode raw))) else none := by
  cases t <;> try contradiction
  all_goals simp [decode, kind, guard]; split <;> rfl

private theorem float_size (p : IEEE.Precision) : 8 * (ObjectShape.scalar (.fp p)).layout.size = p.width := by
  cases p <;> rw [ObjectShape.layout] <;> rfl

private theorem rawbits (p : IEEE.Precision) (bits : IEEE.Raw p) :
    (low bits.toNat.toUInt64 (ObjectShape.scalar (.fp p)).layout.size).toNat = bits.toNat := by
  rw [low_nat, float_size]
  have small := bits.isLt
  change (bits.toNat % 2^64) % 2^p.width = bits.toNat
  cases p <;> simp [IEEE.Precision.width, IEEE.Precision.exponentBits, IEEE.Precision.fractionBits] at small ⊢ <;> omega

theorem Scalar.recovered (h : Scalar t v raw) : decode t (low raw (ObjectShape.scalar t).layout.size) = some v := by
  cases h with
  | boolean ok =>
    have one : (ObjectShape.scalar .boolean).layout.size = 1 := by rw [ObjectShape.layout]
    have valid := UInt64.le_iff_toNat_le.mp ok
    have small : low raw 1 = raw := UInt64.toNat_inj.mp (by rw [low_nat]; change raw.toNat ≤ 1 at valid; omega)
    simp [one, small, decode, ok, guard]
  | fp bits => simp [decode, rawbits, BitVec.ofNat_toNat]
  | int kind lo hi logical_ =>
    simp [integer_size kind, logical kind, integer _ _ lo hi, logical_]

/-- A successful decode supplies the unique canonical input value
    and agrees with the original word on all its stored low bits. -/
theorem canonical (h : decode ty raw = some v) :
    ∃ w, Scalar ty v w ∧ low w (ObjectShape.scalar ty).layout.size = low raw (ObjectShape.scalar ty).layout.size := by
  have original := h
  unfold decode at h
  split at h
  · cases h
    refine ⟨_, .fp _, ?_⟩
    apply UInt64.toNat_inj.mp
    rw [rawbits, low_nat, float_size, BitVec.toNat_ofNat]
  · by_cases valid : raw ≤ 1
    · simp [valid] at h; cases h
      exact ⟨_, .boolean valid, rfl⟩
    · simp [valid,guard] at h; cases h
  · cases k : ty.intDomain? with
    | none => simp [k] at h
    | some d =>
      rw [logical k] at original
      split at original
      · rename_i ok
        cases original
        obtain ⟨lo, hi⟩ := decoded d.rep raw
        exact ⟨_, .int k lo hi ok, by rw [integer_size k, pattern]⟩
      · contradiction

/-- A successful scalar read supplies a canonical carrier whose stored lanes
    reproduce the source bytes, including the original floating-point payload. -/
theorem read_carrier {ty : Ty} (read : readObject (.scalar ty) data base = some v) :
    ∃ raw, Scalar ty v raw ∧ ∀ i < (ObjectShape.scalar ty).layout.size, lane raw i = data[base+i]! := by
  rw [read_scalar] at read
  obtain ⟨raw,value,bits⟩ := canonical read
  refine ⟨raw,value,?_⟩
  intro i hi
  have small := size_le ty
  rw [←lane_low raw small hi,bits,lane_low _ small hi,gather,unpack _ _ small (Nat.lt_of_lt_of_le hi small)]
  simp only [if_pos hi]

end Vive.Core.Reference.ObjectCodec
