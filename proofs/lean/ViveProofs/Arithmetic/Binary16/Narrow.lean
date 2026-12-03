-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Quantize

/-!
# VC-001 · Unique single-rounding specification for binary16 narrowing

`Narrows` selects the nearest significand on the binary16 grid
of the original binary32 or binary64 input. At the largest finite
binade a rounding carry gives signed infinity. Larger binades and
infinities yield signed infinity directly. For NaNs the raw policy
retains the sign and high ten fraction bits, replacing an empty
payload by one. The canonical policy returns 0x7e00.

`narrow_iff` characterizes the unique resulting encoding by
this relation on decoded input and output fields.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields Nearest roundBits roundBits_spec)

variable {p : Precision} {v : Fields}

def infinity (s : Bool) : Fields := ⟨s, 31, 0⟩

def kept (p : Precision) (f : Nat) := max 1 (f / 2^trim p)

def nanFields (p : Precision) (raw : Bool) (v : Fields) : Fields :=
  if raw then ⟨v.negative, 31, kept p v.fraction⟩ else Half.quietFields .binary16

inductive Narrows (p : Precision) (raw : Bool) (v : Fields) : Fields → Prop where
  | finite (limit : v.exponent ≤ lastNormal p) (nearest : Nearest (Floating.significand p v) (2^places p v) q) :
      Narrows p raw v (quantized p v q)
  | overflow (large : lastNormal p < v.exponent) (finite : v.exponent < p.special) :
      Narrows p raw v (infinity v.negative)
  | infinity (special : v.exponent = p.special) (whole : v.fraction = 0) :
      Narrows p raw v (infinity v.negative)
  | nan (special : v.exponent = p.special) (payload : v.fraction ≠ 0) :
      Narrows p raw v (nanFields p raw v)

theorem Narrows.unique (a : Narrows p policy v x) (b : Narrows p policy v y) : x = y := by
  have limit := last_lt p
  cases a <;> cases b <;> first | rfl | omega | skip
  rename_i q _ lo t _ hi
  rw [lo.unique (Nat.two_pow_pos _) hi]

abbrev bad (p : Precision) (v : Fields) := v.exponent = p.special ∧ v.fraction ≠ 0

def target (p : Precision) (raw : Bool) (v : Fields) : Fields :=
  if bad p v then nanFields p raw v
  else if lastNormal p < v.exponent then infinity v.negative
  else quantized p v (rounded p v)

def narrow (p : Precision) (raw : Bool) (x : Vive.IEEE.Raw p) :=
  Half.encode .binary16 (target p raw (Floating.unpack p x))

theorem kept_bound (h : f < p.unit) : 0 < kept p f ∧ kept p f < 1024 := by
  have small : f / 2^trim p < 1024 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rwa [Nat.mul_comm, ← unit_eq]
  unfold kept
  omega

theorem valid_target (h : Floating.Valid p v) : valid (target p raw v) := by
  unfold target
  split
  · cases raw
    · exact Half.quiet_valid _
    · exact ⟨Nat.le_refl _, (kept_bound h.2).2⟩
  split
  · exact ⟨Nat.le_refl _, Nat.two_pow_pos _⟩
  · exact quantized_valid h (by omega)

theorem target_spec (raw : Bool) (h : Floating.Valid p v) : Narrows p raw v (target p raw v) := by
  unfold target
  split
  · rename_i h
    exact .nan h.1 h.2
  rename_i ordinary
  split
  · rename_i large
    have := h.1
    by_cases spec : v.exponent = p.special
    · exact .infinity spec (by unfold bad at ordinary; omega)
    · exact .overflow large (by omega)
  · exact .finite (by omega) (rounded_spec ..)

theorem narrow_fields (raw : Bool) (x : Vive.IEEE.Raw p) : fields (narrow p raw x) = target p raw (Floating.unpack p x) :=
  Half.unpack_encode (valid_target (Floating.unpack_valid ..))

theorem narrow_bits (raw : Bool) (x : Vive.IEEE.Raw p) :
    (narrow p raw x).toNat = Half.encoding .binary16 (target p raw (Floating.unpack p x)) :=
  Half.encoded_nat (valid_target (Floating.unpack_valid ..))

theorem narrow_spec (raw : Bool) (x : Vive.IEEE.Raw p) : Narrows p raw (Floating.unpack p x) (fields (narrow p raw x)) := by
  rw [narrow_fields]
  exact target_spec raw (Floating.unpack_valid ..)

theorem narrow_iff (raw : Bool) (x : Vive.IEEE.Raw p) (y : Raw) :
    narrow p raw x = y ↔ Narrows p raw (Floating.unpack p x) (fields y) := by
  refine ⟨fun eq => eq ▸ narrow_spec raw x, fun h => ?_⟩
  have same := (narrow_spec raw x).unique h
  have bits := congrArg (Half.encode .binary16) same
  simpa only [fields, Half.encode_unpack] using bits

theorem target_nan (raw : Bool) (h : bad p v) : target p raw v = nanFields p raw v := by
  rw [target, if_pos h]

theorem target_finite (raw : Bool) (finite : v.exponent ≤ lastNormal p) :
    target p raw v = quantized p v (rounded p v) := by
  have := last_lt p
  rw [target, if_neg (by unfold bad; omega), if_neg (by omega)]

theorem target_sign (raw : Bool) (preserve : ¬ bad p v ∨ raw = true) : (target p raw v).negative = v.negative := by
  unfold target
  split
  · rcases preserve with h|rfl
    · contradiction
    · rfl
  · split <;> rfl

end ViveProofs.Arithmetic.Binary16
