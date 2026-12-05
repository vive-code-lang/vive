-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.BFloat16.Widen
import ViveProofs.Arithmetic.Floating.Nearest

/-!
# VC-001 · Round-to-nearest bfloat16 narrowing

`Narrows` specifies the result fields for each binary32 encoding.
A finite significand is divided by 2¹⁶ and rounded to the nearest
integer, including the even tie choice. Its leading bit increments
the base exponent. This handles a subnormal reaching the first
normal and a binade carry up to signed infinity. A NaN yields
the positive canonical quiet encoding.

`nearest_pattern` proves the high-bit bias algorithm gives that
same significand rounding. `narrow_iff` identifies the unique
encoding, and `narrow_widen` gives the round trip for all bfloat16
values. `rounds_to_zero` and `overflow` specify the endpoint ties.
-/

namespace ViveProofs.Arithmetic.BFloat16

open Floating (Fields Nearest)
open Vive.IEEE (Number)

def nearest (n : Nat) := (n + 32767 + (n / 65536) % 2) / 65536

theorem nearest_spec (n : Nat) : Nearest n 65536 (nearest n) := by
  unfold nearest
  constructor <;> omega

theorem nearest_iff (n k : Nat) : nearest n = k ↔ Nearest n 65536 k :=
  ⟨fun h => h ▸ nearest_spec n, (nearest_spec n).unique (by decide)⟩

theorem nearest_exact (n : Nat) : nearest (n*65536) = n := by unfold nearest; omega

private theorem nearest_shift (n k : Nat) : nearest (k*131072+n) = k*2 + nearest n := by
  unfold nearest
  omega

abbrev sig := Floating.significand .binary32
abbrev small := Floating.Valid .binary32
abbrev source := Floating.unpack .binary32

/-- Form the bfloat16 fields after rounding the binary32 significand.
    128 is the leading bit for a normal target, and 256 carries into
    the next binade. At a subnormal input the exponent base is zero. -/
def quantized (x : Fields) (q : Nat) : Fields :=
  ⟨x.negative, (x.exponent - 1) + q/128, q%128⟩

def infinite (sign : Bool) : Fields := ⟨sign, 255, 0⟩

inductive Narrows (v : Fields) : Fields → Prop where
  | finite (finite : v.exponent < 255) (rounded : Nearest (sig v) 65536 q) : Narrows v (quantized v q)
  | infinity (special : v.exponent = 255) (zero : v.fraction = 0) : Narrows v (infinite v.negative)
  | nan (special : v.exponent = 255) (payload : v.fraction ≠ 0) : Narrows v (Half.quietFields .bfloat16)

theorem Narrows.unique (h : Narrows x y) (t : Narrows x z) : y = z := by
  cases h <;> cases t <;> first | rfl | omega | skip
  rename_i q pos a r _ b
  rw [a.unique (by decide) b]

theorem rounded_bounds {v : Fields} (ok : small v) (n : Nearest (sig v) 65536 q) :
    (if v.exponent = 0 then q ≤ 128 else 128 ≤ q ∧ q ≤ 256) := by
  have low := n.lower
  have high := n.upper
  have inRange : v.fraction < 8388608 := ok.2
  have m : sig v = (if v.exponent = 0 then 0 else 8388608) + v.fraction := rfl
  by_cases zero : v.exponent = 0 <;> simp only [m, zero, ↓reduceIte] at low high ⊢ <;> omega

theorem quantized_valid (ok : small v) (finite : v.exponent < 255) (n : Nearest (sig v) 65536 q) :
    valid (quantized v q) := by
  change v.exponent - 1 + q/128 ≤ 255 ∧ q%128 < 128
  have bound := rounded_bounds ok n
  split at bound <;> omega

private def base (v : Fields) := (if v.negative then 16384 else 0) + (v.exponent - 1) * 64

private theorem base_pattern (v : Fields) : Floating.encoding .binary32 v = base v * 131072 + sig v := by
  change (if v.negative then 2^31 else 0) + v.exponent * 2^23 + v.fraction =
    ((if v.negative then 16384 else 0) + (v.exponent - 1) * 64) * 131072 +
      ((if v.exponent = 0 then 0 else 2^23) + v.fraction)
  split <;> split <;> omega

theorem nearest_pattern (v : Fields) :
    nearest (Floating.encoding .binary32 v) = Half.encoding .bfloat16 (quantized v (nearest (sig v))) := by
  rw [base_pattern, nearest_shift]
  change ((if v.negative then 16384 else 0) + (v.exponent - 1) * 64) * 2 + nearest (sig v) =
    (if v.negative then 32768 else 0) + (v.exponent-1+nearest (sig v)/128)*128 + nearest (sig v)%128
  split <;> omega

abbrev nan32 (x : Single) := (source x).exponent = 255 ∧ (source x).fraction ≠ 0

def narrow (x : Single) := if nan32 x then quiet else BitVec.ofNat 16 (nearest x.toNat)

private theorem raw_value (x : Single) : Floating.encoding .binary32 (source x) = x.toNat := by
  rw [← Floating.encoded_nat (Floating.unpack_valid ..), Floating.encode_unpack]

theorem non_nan (x : Single) (ordinary : ¬ nan32 x) :
    narrow x = Half.encode .bfloat16 (quantized (source x) (nearest (sig (source x)))) := by
  rw [narrow, if_neg ordinary, ← raw_value x, nearest_pattern]
  rfl

theorem finite_fields (x : Single) (ordinary : (source x).exponent < 255) :
    fields (narrow x) = quantized (source x) (nearest (sig (source x))) := by
  have valid := quantized_valid (Floating.unpack_valid ..) ordinary (nearest_spec _)
  have regular : ¬ nan32 x := fun h => by have := h.1; omega
  rw [non_nan x regular]
  exact Half.unpack_encode valid

private theorem infinite_fields (v : Fields) (special : v.exponent = 255) (zero : v.fraction = 0) :
    quantized v (nearest (sig v)) = infinite v.negative := by
  unfold quantized sig Floating.significand
  rw [special, zero]
  rfl

theorem preserve_infinity (x : Single) (special : (source x).exponent = 255) (zero : (source x).fraction = 0) :
    fields (narrow x) = infinite (source x).negative := by
  have regular : ¬ nan32 x := fun h => h.2 zero
  rw [non_nan x regular, infinite_fields (source x) special zero]
  exact Half.unpack_encode ⟨Nat.le_refl _, Nat.two_pow_pos _⟩

theorem narrow_spec (x : Single) : Narrows (source x) (fields (narrow x)) := by
  have bound : (source x).exponent ≤ 255 := (Floating.unpack_valid ..).1
  by_cases finite : (source x).exponent < 255
  · rw [finite_fields x finite]
    exact .finite finite (nearest_spec _)
  have special : (source x).exponent = 255 := by omega
  by_cases zero : (source x).fraction = 0
  · rw [preserve_infinity x special zero]
    exact .infinity special zero
  · rw [narrow, if_pos ⟨special, zero⟩]
    change Narrows (source x) (Half.unpack .bfloat16 (Half.quiet .bfloat16))
    rw [Half.unpack_quiet]
    exact .nan special zero

theorem narrow_iff (x : Single) (y : Raw) : narrow x = y ↔ Narrows (source x) (fields y) := by
  refine ⟨fun eq => eq ▸ narrow_spec x, fun h => ?_⟩
  have same := (narrow_spec x).unique h
  have bits := congrArg (Half.encode .bfloat16) same
  simpa only [fields, Half.encode_unpack] using bits

theorem narrow_widen (x : Raw) : narrow (widen x) = if nan x then quiet else x := by
  have test : nan32 (widen x) ↔ nan x := widen_nan x
  have bits : (widen x).toNat = x.toNat * 65536 := widen_pattern x
  simp [narrow, test, bits, nearest_exact]

theorem finite_sign (x : Single) (finite : (source x).exponent < 255) :
    (fields (narrow x)).negative = (source x).negative := by rw [finite_fields x finite]; rfl

theorem rounds_to_zero (x : Single) (finite : (source x).exponent < 255) :
    ((fields (narrow x)).exponent = 0 ∧ (fields (narrow x)).fraction = 0) ↔
      (source x).exponent = 0 ∧ (source x).fraction ≤ 0x8000 := by
  rw [finite_fields x finite]
  generalize source x = v at *
  change (v.exponent - 1 + nearest (sig v) / 128 = 0 ∧ nearest (sig v) % 128 = 0) ↔ _
  change (v.exponent - 1 + nearest ((if v.exponent = 0 then 0 else 8388608) + v.fraction) / 128 = 0 ∧
    nearest ((if v.exponent = 0 then 0 else 8388608) + v.fraction) % 128 = 0) ↔ _
  split <;> unfold nearest <;> omega

theorem overflow (x : Single) (finite : (source x).exponent < 255) :
    (fields (narrow x)).exponent = 255 ↔ (source x).exponent = 254 ∧ 0x7f8000 ≤ (source x).fraction := by
  rw [finite_fields x finite]
  have small : (source x).fraction < 8388608 := (Floating.unpack_valid ..).2
  generalize source x = v at *
  change v.exponent-1 + nearest ((if v.exponent = 0 then 0 else 8388608) + v.fraction)/128 = 255 ↔ _
  split <;> unfold nearest <;> omega

/-- A single magnitude limit checks both finiteness and representable
    nearest-even rounding. A row can reduce magnitudes before testing it. -/
theorem finite_limit (x : Single) :
    x.toNat % 2^31 < 0x7f7f8000 ↔
      (source x).exponent < 255 ∧ (fields (narrow x)).exponent < 255 := by
  have exponent : (source x).exponent = x.toNat / 2^23 % 256 := rfl
  have fraction : (source x).fraction = x.toNat % 2^23 := rfl
  by_cases finite : (source x).exponent < 255
  · have bound : (fields (narrow x)).exponent ≤ 255 := (Half.unpack_valid ..).1
    have cutoff := overflow x finite
    omega
  · omega

theorem nan_canonical (x : Single) (invalid : nan32 x) : (narrow x).toNat = 0x7fc0 := by
  rw [narrow, if_pos invalid]
  rfl

end ViveProofs.Arithmetic.BFloat16
