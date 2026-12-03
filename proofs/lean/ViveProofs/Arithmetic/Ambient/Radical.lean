-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Result
import ViveProofs.Arithmetic.Floating.SquareRoot

/-!
# The directed grid cell of a square root

The positive input has a normal square root in the same format.
After selecting that binade, the scaled radicand is an integer.
Its square is bracketed by adjacent integer squares for each
directed mode. Nearest uses the existing strict midpoint bounds.
The result stays in the binade or carries into the next one.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

def RadicalCell (n q : Nat) : Direction → Prop
  | .nearest => RootCell n 1 q
  | .floor => q*q ≤ n ∧ n < (q+1)*(q+1)
  | .ceil => n ≤ q*q ∧ (0 < q → (q-1)*(q-1) < n)

def rootCoeff (dir : Direction) (n : Nat) :=
  match dir with
  | .nearest => IntegerSqrt.nearest n
  | .floor => IntegerSqrt.floor n
  | .ceil =>
    let q := IntegerSqrt.floor n
    if q*q = n then q else q+1

private theorem squares {a b : Nat} (h : a ≤ b) : a*a ≤ b*b := Nat.mul_le_mul h h

private theorem squares_lt {a b : Nat} (h : a < b) : a*a < b*b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h)) (Nat.mul_lt_mul_of_pos_left h (by omega))

theorem rootCoeff_spec (dir : Direction) (n : Nat) : RadicalCell n (rootCoeff dir n) dir := by
  cases dir with
  | nearest => exact integerRoot_spec n
  | floor => exact IntegerSqrt.floor_bounds n
  | ceil =>
    let q := IntegerSqrt.floor n
    obtain ⟨lo,hi⟩ := IntegerSqrt.floor_bounds n
    change q*q ≤ n at lo
    change n < (q+1)*(q+1) at hi
    change RadicalCell n (if q*q = n then q else q+1) .ceil
    split
    · refine ⟨by omega, fun pos => ?_⟩
      have := squares_lt (show q-1 < q by omega)
      omega
    · exact ⟨by omega, fun _ => by rw [Nat.add_sub_cancel]; omega⟩

theorem RadicalCell.unique (x : RadicalCell n a dir) (y : RadicalCell n b dir) : a = b := by
  have no : ∀ a b, RadicalCell n a dir → RadicalCell n b dir → ¬ a < b := by
    intro i j iCell jCell lt
    cases dir with
    | nearest => exact (Nat.ne_of_lt lt) (RootCell.unique iCell jCell)
    | floor =>
      have := squares (show i+1 ≤ j from lt)
      have := jCell.1
      have := iCell.2
      omega
    | ceil =>
      have := squares (show i ≤ j-1 by omega)
      have := jCell.2 (by omega)
      have := iCell.1
      omega
  have := no _ _ x y
  have := no _ _ y x
  omega

theorem RadicalCell.bounds (c : RadicalCell n q dir) (lo : a*a ≤ n) (hi : n ≤ b*b) : a ≤ q ∧ q ≤ b := by
  cases dir with
  | nearest => exact RootCell.bounds c (by simpa using lo) (by simpa using hi)
  | floor =>
    constructor
    · apply Nat.le_of_not_gt
      intro lt
      exact (Nat.not_le.mpr c.2) (Nat.le_trans (squares lt) lo)
    · apply Nat.le_of_not_gt
      intro lt
      exact (Nat.not_le.mpr (squares_lt lt)) (Nat.le_trans c.1 hi)
  | ceil =>
    constructor
    · apply Nat.le_of_not_gt
      intro lt
      exact (Nat.not_le.mpr (squares_lt lt)) (Nat.le_trans lo c.1)
    · apply Nat.le_of_not_gt
      intro lt
      exact (Nat.not_le.mpr (c.2 (by omega))) (Nat.le_trans hi (squares (by omega)))

def radicand (n : Nat) (t k : Int) := n * 2^(t-2*k).toNat

def RadicalResult (p : Precision) (dir : Direction) (n : Nat) (t : Int) (raw : Raw p) : Prop :=
  ∃ e q, RootBinade n t e ∧ 2*(e-p.fractionBits) ≤ t ∧
    RadicalCell (radicand n t (e-p.fractionBits)) q dir ∧ GridResult p false e q (unpack p raw)

def radical (p : Precision) (dir : Direction) (n : Nat) (t : Int) :=
  let k := ((n.log2 : Int) + t) / 2 - p.fractionBits
  pack p false (rootCoeff dir (radicand n t k)) 1 k

private theorem coeff_bound {p : Precision} (g : RootBinade n t e) (shift : 2*(e-p.fractionBits) ≤ t)
    (cell : RadicalCell (radicand n t (e-p.fractionBits)) q dir) : p.unit ≤ q ∧ q ≤ 2*p.unit := by
  have b := g.squares (p := p)
  simp only [show (-(t-2*(e-p.fractionBits))).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at b
  exact cell.bounds b.1 (Nat.le_of_lt b.2)

theorem radical_spec (f : Finite p n t) (hn : 0 < n) : RadicalResult p dir n t (radical p dir n t) := by
  have g := rootBinade_spec (t := t) hn
  obtain ⟨lo,hi,shift⟩ := g.range hn f
  let k := ((n.log2 : Int) + t) / 2 - p.fractionBits
  have cell := rootCoeff_spec dir (radicand n t k)
  obtain ⟨lead,bound⟩ := coeff_bound g shift cell
  exact ⟨_,_,g,shift,cell,pack_significand lo hi lead bound⟩

theorem RadicalResult.unique (a : RadicalResult p dir n t x) (b : RadicalResult p dir n t y) : x = y := by
  obtain ⟨_,_,g,_,c,r⟩ := a
  obtain ⟨_,_,g',_,c',r'⟩ := b
  cases g.unique g'
  cases c.unique c'
  rw [← encode_unpack p x, r.unique r', encode_unpack]

theorem RadicalResult.normal (h : RadicalResult p dir n t x) (hn : 0 < n) (f : Finite p n t) :
    0 < (unpack p x).exponent ∧ (unpack p x).exponent < p.special := by
  obtain ⟨e,q,g,shift,c,r⟩ := h
  obtain ⟨lo,hi,_⟩ := g.range hn f
  obtain ⟨lead,_⟩ := coeff_bound g shift c
  have := special_bias p
  generalize unpack p x = v at r ⊢
  cases r <;> dsimp only <;> omega

theorem RadicalResult.nearest (h : RadicalResult p .nearest n t raw) : PositiveRoot p n t raw := by
  obtain ⟨e,q,g,shift,c,r⟩ := h
  refine ⟨e,q,g,?_,r⟩
  rw [RootNearest, show (2*(e-p.fractionBits)-t).toNat = 0 by omega, Nat.pow_zero]
  exact c

end ViveProofs.Arithmetic.Ambient
