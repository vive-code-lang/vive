-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Binade
import ViveProofs.Arithmetic.Floating.Observation

/-!
# VC-007 · Rounding a rational value to a floating-point encoding

`Rounding` specifies the fields for a signed magnitude (n/d) × 2^scale.
For positive magnitude it uses the unique binary grid whose interval
contains the exact value, clamped at the minimum normal exponent.
The nearest grid point must satisfy the half-unit bounds and tie rule.
`GridResult` specifies the resulting significand and stored exponent.
The top point carries into the next binade, reaching infinity above
the largest normal exponent. The bottom grid includes both subnormals
and zero with the original sign.

`pack_iff` identifies the unique encoding produced by the reference
packer for any positive denominator and any signed scale.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

variable {scale : Int}

theorem bias_pos (p : Precision) : 0 < p.bias := by cases p <;> decide

theorem special_bias (p : Precision) : (p.special : Int) = 2 * p.bias + 1 := by
  cases p <;> decide

/-- Map a rounded significand on grid e to its stored fields. -/
inductive GridResult (p : Precision) (s : Bool) (e : Int) (q : Nat) : Fields → Prop where
  | overflow (high : p.bias < e ∨ e = p.bias ∧ q = 2 * p.unit) :
      GridResult p s e q ⟨s, p.special, 0⟩
  | subnormal (bottom : e = 1 - p.bias) (tiny : q < p.unit) :
      GridResult p s e q ⟨s, 0, q⟩
  | normal (low : 1 - p.bias ≤ e) (high : e ≤ p.bias) (lead : p.unit ≤ q) (fits : q < 2 * p.unit) :
      GridResult p s e q ⟨s, (e + p.bias).toNat, q - p.unit⟩
  | carry (low : 1 - p.bias ≤ e) (high : e < p.bias) (top : q = 2 * p.unit) :
      GridResult p s e q ⟨s, (e + 1 + p.bias).toNat, 0⟩

theorem GridResult.unique (a : GridResult p s e q x) (b : GridResult p s e q y) : x = y := by
  have := bias_pos p
  cases a <;> cases b <;> first | rfl | omega

theorem GridResult.valid (result : GridResult p s e q v) : Valid p v := by
  have := unit_pos p
  have := special_bias p
  cases result <;> simp only [Valid] <;> omega

private theorem GridResult.encoded (h : GridResult p s e q v) :
    GridResult p s e q (unpack p (encode p v)) := by
  rw [unpack_encode h.valid]
  exact h

/-- Adding the whole rounded significand contributes its leading bit
    and any carry to the stored exponent. -/
private theorem GridResult.rounded (r : GridResult p s e q v) (hi : e ≤ p.bias) :
    p.rounded s e q = encode p v := by
  have same : (e+p.bias-1).toNat * p.unit + q = v.exponent * p.unit + v.fraction := by
    cases r with
    | subnormal low _ => simp [low]
    | normal low _ lead _ =>
      have step : (e + p.bias).toNat = (e + p.bias - 1).toNat + 1 := by omega
      simp only [step, Nat.add_mul, Nat.one_mul]
      omega
    | carry low _ top =>
      have step : (e + 1 + p.bias).toNat = (e + p.bias - 1).toNat + 2 := by omega
      simp only [step, top, Nat.add_mul, Nat.add_zero]
    | overflow high =>
      have := special_bias p
      have := bias_pos p
      have step : p.special = (e + p.bias - 1).toNat + 2 := by omega
      simp only [step, Nat.add_mul, Nat.add_zero]
      omega
  have sign : s = v.negative := by cases r <;> rfl
  simp only [Precision.rounded, Precision.fields, encode, encoding, signWeight, Nat.add_assoc, sign, same]

theorem significand_spec {p : Precision} (lo : 1-p.bias ≤ e) (hi : e ≤ p.bias)
    (bound : q ≤ 2*p.unit) (bottom : q < p.unit → e = 1-p.bias) :
    GridResult p s e q (unpack p (p.rounded s e q)) := by
  have result : ∃ v, GridResult p s e q v := by
    by_cases tiny : q < p.unit
    · exact ⟨_, .subnormal (bottom tiny) tiny⟩
    by_cases fits : q < 2*p.unit
    · exact ⟨_, .normal lo hi (by omega) fits⟩
    by_cases top : e = p.bias
    · exact ⟨_, .overflow (.inr ⟨top, by omega⟩)⟩
    exact ⟨_, .carry lo (by omega) (by omega)⟩
  obtain ⟨v,r⟩ := result
  rw [r.rounded hi]
  exact r.encoded

/-- Declarative rounding to the fields of a floating-point number. -/
inductive Rounding (p : Precision) (s : Bool) (n d : Nat) (scale : Int) : Fields → Prop where
  | zero (zero : n = 0) : Rounding p s n d scale ⟨s, 0, 0⟩
  | positive (nonzero : 0 < n) (grid : Grid p n d scale e)
      (rounded : GridNearest n d (gridShift p scale e) q) (result : GridResult p s e q v) :
      Rounding p s n d scale v

def Rounded (p : Precision) (s : Bool) (n d : Nat) (scale : Int) (raw : Raw p) : Prop :=
  Rounding p s n d scale (unpack p raw)

theorem Rounding.valid (r : Rounding p s n d scale v) : Valid p v := by
  cases r with
  | zero => exact ⟨Nat.zero_le _, unit_pos p⟩
  | positive _ _ _ result => exact result.valid

theorem Rounding.unique (r : Rounding p s n d scale v) (positive : 0 < d)
    (other : Rounding p s n d scale w) : v = w := by
  cases r with
  | zero => cases other <;> first | rfl | omega
  | positive pos grid near out =>
    cases other with
    | zero => omega
    | positive _ grid' near' out' =>
      cases grid.unique grid'
      cases Nearest.unique near (Nat.mul_pos positive (Nat.two_pow_pos _)) near'
      exact out.unique out'

theorem Rounded.unique (r : Rounded p s n d scale x) (positive : 0 < d)
    (other : Rounded p s n d scale y) : x = y := by
  rw [← encode_unpack p x, Rounding.unique r positive other, encode_unpack]

theorem Rounding.sign (r : Rounding p s n d scale v) : v.negative = s := by
  cases r with
  | zero => rfl
  | positive _ _ _ result => cases result <;> rfl

theorem Rounded.non_nan (r : Rounded p s n d scale bits) : ¬ IsNaN p bits := by
  have valid : ∀ v, Rounding p s n d scale v → v.exponent < p.special ∨ v.fraction = 0 := by
    intro v h
    cases h with
    | zero => exact Or.inr rfl
    | positive _ _ _ result =>
      have := special_pos p
      have := special_bias p
      cases result <;> first | exact Or.inr rfl | apply Or.inl; dsimp only; omega
  obtain low | zero := valid _ r <;> unfold IsNaN <;> dsimp only <;> omega

theorem pack_spec (p : Precision) (s : Bool) (n d : Nat) (scale : Int) (hd : 0 < d) :
    Rounded p s n d scale (pack p s n d scale) := by
  by_cases zero : n = 0
  · simp only [Rounded, pack, zero, beq_self_eq_true, ↓reduceIte]
    have v : Valid p ⟨s, 0, 0⟩ := ⟨Nat.zero_le _, unit_pos p⟩
    change Rounding p s 0 d scale (unpack p (encode p ⟨s, 0, 0⟩))
    rw [unpack_encode v]
    exact .zero rfl
  have hn := Nat.pos_of_ne_zero zero
  let e := max (1 - p.bias) (logRatio n d + scale)
  let q := nearestEven n d (gridShift p scale e)
  have g : Grid p n d scale e := grid_spec p scale hn hd
  have r : GridNearest n d (gridShift p scale e) q := nearestEven_spec hd
  obtain ⟨bound, bottom⟩ := g.bounds hd r
  apply Rounding.positive hn g r
  simp only [pack, beq_iff_eq, zero, ↓reduceIte]
  change GridResult p s e q (unpack p (if p.bias < e then encode p ⟨s,p.special,0⟩ else p.rounded s e q))
  split
  · exact (GridResult.overflow (Or.inl (by assumption))).encoded
  · exact significand_spec g.1 (by omega) bound bottom

theorem pack_iff (hd : 0 < d) : pack p s n d scale = raw ↔ Rounded p s n d scale raw := by
  have ok := pack_spec p s n d scale hd
  exact ⟨fun eq => eq ▸ ok, ok.unique hd⟩

end ViveProofs.Arithmetic.Floating
