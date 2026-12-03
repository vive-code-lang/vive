-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Grid

/-!
# Four-mode rounding of a finite ratio

The selected binade gives the binary spacing, including the minimum
spacing used by subnormals. The coefficient belongs to the cell for
the selected direction on magnitudes. Its upper endpoint can carry
into the next binade. Overflow in the floor direction returns the
largest finite magnitude, while nearest or ceiling gives infinity
when their selected coefficient crosses the overflow boundary.

The specification gives a unique representation and the executable
packer computes it for every positive denominator. Under nearest,
it agrees bit-for-bit with the production reference packer.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating
variable {t : Int}

def top (p : Precision) (s : Bool) : Fields := ⟨s,p.special-1,p.unit-1⟩

def clip (p : Precision) (dir : Direction) (v : Fields) :=
  if dir = .floor ∧ v.exponent = p.special then top p v.negative else v

def emit (p : Precision) (dir : Direction) (v : Fields) := encode p (clip p dir v)

def fields (p : Precision) (s : Bool) (e : Int) (q : Nat) : Fields :=
  if p.bias < e ∨ e = p.bias ∧ q = 2*p.unit then ⟨s,p.special,0⟩
  else if q < p.unit then ⟨s,0,q⟩
  else if q = 2*p.unit then ⟨s,(e+1+p.bias).toNat,0⟩
  else ⟨s,(e+p.bias).toNat,q-p.unit⟩

theorem fields_spec (lo : 1 - p.bias ≤ e) (hi : q ≤ 2*p.unit) (bottom : q < p.unit → e = 1 - p.bias) :
    GridResult p s e q (fields p s e q) := by
  unfold fields
  split
  · exact .overflow (by assumption)
  split
  · exact .subnormal (bottom (by assumption)) (by assumption)
  split
  · exact .carry lo (by omega) (by assumption)
  · exact .normal lo (by omega) (by omega) (by omega)

def exponent (p : Precision) (n d : Nat) (t : Int) := max (1 - p.bias) (logRatio n d + t)

def candidate (p : Precision) (dir : Direction) (s : Bool) (n d : Nat) (t : Int) : Fields :=
  let e := exponent p n d t
  fields p s e (scaled dir n d (gridShift p t e))

def round (p : Precision) (dir : Direction) (s : Bool) (n d : Nat) (t : Int) : Raw p :=
  if n = 0 then zero p s else emit p dir (candidate p dir s n d t)

inductive Rounds (p : Precision) (dir : Direction) (s : Bool) (n d : Nat) (t : Int) : Raw p → Prop where
  | zero (h : n = 0) : Rounds p dir s n d t (zero p s)
  | positive (hn : 0 < n) (grid : Grid p n d t e) (cell : ScaledCell dir n d (gridShift p t e) q)
      (select : GridResult p s e q v) : Rounds p dir s n d t (emit p dir v)

theorem candidate_spec (hn : 0 < n) (hd : 0 < d) :
    GridResult p s (exponent p n d t) (scaled dir n d (gridShift p t (exponent p n d t))) (candidate p dir s n d t) := by
  have g := grid_spec p t hn hd
  have c := (scaled_iff (dir := dir) (n := n) (shift := gridShift p t (exponent p n d t)) hd).mp rfl
  obtain ⟨hi,small⟩ := bounds g hd c
  exact fields_spec g.1 hi small

theorem round_spec (hd : 0 < d) : Rounds p dir s n d t (round p dir s n d t) := by
  unfold round
  split
  · exact .zero (by assumption)
  · have hn : 0 < n := by omega
    exact .positive hn (grid_spec p t hn hd) ((scaled_iff hd).mp rfl) (candidate_spec hn hd)

theorem Rounds.unique (a : Rounds p dir s n d t x) (hd : 0 < d) (b : Rounds p dir s n d t y) : x = y := by
  cases a <;> cases b <;> first | rfl | omega | skip
  case positive.positive _ grid cell select _ _ _ _ grid' cell' select' =>
    cases grid.unique grid'
    cases Cell.unique cell (Nat.mul_pos hd (Nat.two_pow_pos _)) cell'
    cases select.unique select'
    rfl

theorem round_iff (hd : 0 < d) : round p dir s n d t = x ↔ Rounds p dir s n d t x :=
  ⟨fun eq => eq ▸ round_spec hd, (round_spec hd).unique hd⟩

theorem nearest_compatible (h : Rounds p .nearest s n d t x) : Rounded p s n d t x := by
  cases h with
  | zero z =>
    have v : Valid p ⟨s,0,0⟩ := ⟨Nat.zero_le _, unit_pos p⟩
    change Rounding p s n d t (unpack p (encode p ⟨s,0,0⟩))
    rw [unpack_encode v]
    exact .zero z
  | positive pos g c r =>
    simp only [emit, clip, reduceCtorEq, false_and, ↓reduceIte, Rounded, unpack_encode r.valid]
    exact .positive pos g c r

theorem nearest_eq (hd : 0 < d) : round p .nearest s n d t = pack p s n d t :=
  ((pack_iff hd).mpr (nearest_compatible (round_spec hd))).symm

def signedRound (p : Precision) (mode : Mode) (s : Bool) (n d : Nat) (t : Int) :=
  round p (modeDirection mode s) s n d t

theorem signed_round_iff (hd : 0 < d) :
    signedRound p mode s n d t = x ↔ Rounds p (modeDirection mode s) s n d t x := round_iff hd

theorem signed_nearest (hd : 0 < d) : signedRound p .nearest s n d t = pack p s n d t := nearest_eq hd

end ViveProofs.Arithmetic.Ambient
