-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Exact
import ViveProofs.Arithmetic.Floating.RootCell

/-!
# VC-007 · Correct rounding of square root

For a positive finite operand, `PositiveRoot` describes the output
fields using the unique binade of the mathematical root and the two
squared midpoints around its nearest significand. Its result is always
normal, even for a subnormal input. The encoder stores the rounded
significand directly. `pack_significand` proves that packing it as
a scaled integer gives the same fields, including a carry.

`sqrt_iff` identifies the unique reference result for all inputs.
`sqrt_agrees` specifies the language's permitted results. Both zeros
retain their signs. Positive infinity is fixed. Negative nonzero
inputs and NaNs give a quiet NaN.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

private theorem repack_finite (r : GridResult p s e q v) (hi : e ≤ p.bias) (fits : q < 2 * p.unit) :
    pack p s q 1 (e - p.fractionBits) = encode p v :=
  pack_decoded ((decode_encode r.valid).trans (r.finite_value hi fits))

/-- Packing an already rounded normal significand is exact. The top
    endpoint is represented by the leading bit in the next binade. -/
theorem pack_significand {p : Precision} (lo : 1 - p.bias ≤ e) (hi : e < p.bias)
    (lead : p.unit ≤ q) (bound : q ≤ 2 * p.unit) :
    GridResult p s e q (unpack p (pack p s q 1 (e - p.fractionBits))) := by
  by_cases fits : q < 2 * p.unit
  · have r := GridResult.normal (s := s) lo (Int.le_of_lt hi) lead fits
    rw [repack_finite r (Int.le_of_lt hi) fits, unpack_encode r.valid]
    exact r
  have top : q = 2 * p.unit := by omega
  have same : Same q 1 (e - p.fractionBits) p.unit 1 (e + 1 - p.fractionBits) := by
    have a : (e - (p.fractionBits : Int) - (e + 1 - p.fractionBits)).toNat = 0 := by omega
    have b : (e + 1 - (p.fractionBits : Int) - (e - p.fractionBits)).toNat = 1 := by omega
    simp only [Same, a, b, Nat.pow_zero, Nat.pow_one, Nat.mul_one]
    omega
  have fits' : p.unit < 2 * p.unit := by have := unit_pos p; omega
  have r := GridResult.normal (p := p) (s := s) (e := e + 1) (by omega) (by omega)
    (Nat.le_refl p.unit) fits'
  rw [same.pack_eq Nat.zero_lt_one Nat.zero_lt_one, repack_finite r (by omega) fits',
    unpack_encode r.valid, Nat.sub_self]
  exact .carry lo hi top

/-- The root binade and nearest coefficient determine the output fields. -/
def PositiveRoot (p : Precision) (n : Nat) (t : Int) (raw : Raw p) : Prop :=
  ∃ e q, RootBinade n t e ∧ RootNearest n t (e - p.fractionBits) q ∧
    GridResult p false e q (unpack p raw)

theorem PositiveRoot.unique (h : PositiveRoot p n t a) (other : PositiveRoot p n t b) : a = b := by
  obtain ⟨e, q, g, c, out⟩ := h
  obtain ⟨_, _, g', c', out'⟩ := other
  cases g.unique g'
  cases RootCell.unique c c'
  rw [← encode_unpack p a, out.unique out', encode_unpack]

theorem PositiveRoot.normal (h : PositiveRoot p n t a) (positive : 0 < n) (f : Finite p n t) :
    (unpack p a).negative = false ∧ 0 < (unpack p a).exponent ∧ (unpack p a).exponent < p.special := by
  obtain ⟨e, q, g, c, out⟩ := h
  obtain ⟨lo, hi, _⟩ := g.range positive f
  obtain ⟨lead, _⟩ := g.rounded_bounds c
  have := special_bias p
  generalize unpack p a = v at out ⊢
  cases out <;> dsimp only <;> first | omega | exact ⟨rfl, by omega, by omega⟩

private theorem positive_spec (f : Finite p n t) (positive : 0 < n) :
    let e := ((n.log2 : Int) + t) / 2
    let k := e - p.fractionBits
    PositiveRoot p n t (p.rounded false e (IntegerSqrt.nearest (n <<< (t - 2 * k).toNat))) := by
  have g := rootBinade_spec (t := t) positive
  obtain ⟨lo, hi, shift⟩ := g.range positive f
  have cell := rootNearest_spec (n := n) shift
  obtain ⟨lead, bound⟩ := g.rounded_bounds cell
  exact ⟨_, _, g, cell, significand_spec lo (Int.le_of_lt hi) bound (by omega)⟩

/-- A classified special result or the radical √(n × 2^t). -/
inductive Root where
  | known (num : Exact)
  | radical (n : Nat) (t : Int)

def Root.ofNumber : Number → Root
  | .finite s 0 t => .known (.rational s 0 1 t)
  | .finite false n t => .radical n t
  | .infinity false => .known (.infinity false)
  | _ => .known .invalid

def Root.valid (p : Precision) : Root → Prop
  | .known num => num.valid
  | .radical n t => 0 < n ∧ Finite p n t

def Root.bits (p : Precision) (root : Root) (raw : Raw p) : Prop :=
  match root with
  | .known num => ResultBits p num raw
  | .radical n t => PositiveRoot p n t raw

def Root.permitted (p : Precision) (root : Root) (raw : Raw p) : Prop :=
  match root with
  | .known num => Permitted p num raw
  | .radical n t => PositiveRoot p n t raw

def root (p : Precision) (a : Raw p) := Root.ofNumber (value p (unpack p a))

theorem root_valid (p : Precision) (a : Raw p) : (root p a).valid p := by
  rw [root, ← decode_eq]
  cases h : decode p a with
  | finite s n t =>
    cases n <;> cases s <;> first
      | exact True.intro
      | exact Nat.zero_lt_one
      | exact ⟨Nat.zero_lt_succ _, finite_of_decode h⟩
  | infinity s => cases s <;> exact True.intro
  | nan => exact True.intro

theorem Root.bits_iff (h : Root.bits p x a) (v : x.valid p) : a = b ↔ Root.bits p x b := by
  cases x with
  | known => exact ResultBits.iff h v
  | radical => exact ⟨fun eq => eq ▸ h, PositiveRoot.unique h⟩

theorem Root.agreement (h : Root.bits p x a) (v : x.valid p) :
    agrees p a b ↔ Root.permitted p x b := by
  cases x with
  | known => exact ResultBits.agreement h v
  | radical n t =>
    have bound := (PositiveRoot.normal h v.1 v.2).2.2
    have notNan : ¬ IsNaN p a := by unfold IsNaN; dsimp only; omega
    simpa [agrees_iff, Admits, notNan, Root.bits, Root.permitted] using Root.bits_iff (b := b) h v

theorem sqrt_spec (p : Precision) (a : Raw p) : (root p a).bits p (sqrt p a) := by
  rw [root, ← decode_eq, sqrt]
  cases h : decode p a with
  | finite s n t =>
    cases n with
    | zero => cases s <;> exact pack_spec p _ 0 1 t Nat.zero_lt_one
    | succ n =>
      cases s with
      | false => exact positive_spec (finite_of_decode h) (Nat.zero_lt_succ n)
      | true => rfl
  | infinity s => cases s <;> rfl
  | nan => rfl

theorem sqrt_iff (p : Precision) (a raw : Raw p) :
    sqrt p a = raw ↔ (root p a).bits p raw :=
  Root.bits_iff (sqrt_spec ..) (root_valid ..)

theorem sqrt_agrees (p : Precision) (a raw : Raw p) :
    agrees p (sqrt p a) raw ↔ (root p a).permitted p raw :=
  Root.agreement (sqrt_spec ..) (root_valid ..)

theorem sqrt_zero (p : Precision) (s : Bool) : sqrt p (zero p s) = zero p s := by
  rw [sqrt, decode_zero]
  cases s <;> rfl

/-- Every positive finite input, including a subnormal, gives a
    positive normal result. -/
theorem sqrt_positive_normal (h : decode p a = .finite false n t) (pos : 0 < n) :
    let v := unpack p (sqrt p a)
    v.negative = false ∧ 0 < v.exponent ∧ v.exponent < p.special := by
  have r := sqrt_spec p a
  rw [root, ← decode_eq, h] at r
  cases n with
  | zero => omega
  | succ => exact PositiveRoot.normal r pos (finite_of_decode h)

end ViveProofs.Arithmetic.Floating
