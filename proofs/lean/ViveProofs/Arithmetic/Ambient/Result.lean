-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Rounding
import ViveProofs.Arithmetic.Floating.Arithmetic

/-!
# Floating results under an ambient rounding mode

A rational result uses the specified cell for the direction selected
by its sign. Infinity keeps its sign. An invalid arithmetic result
admits the quiet NaN encodings. The executable representative is
canonical at NaN and unique on all numerical results. For nearest
rounding, the representative is the ordinary IEEE reference.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

def finish (p : Precision) (mode : Mode) : Exact → Raw p
  | .rational s n d t => signedRound p mode s n d t
  | .infinity s => infinity p s
  | .invalid => quietNaN p

def Result (p : Precision) (mode : Mode) (num : Exact) (raw : Raw p) : Prop :=
  match num with
  | .rational s n d t => Rounds p (modeDirection mode s) s n d t raw
  | .infinity s => raw = infinity p s
  | .invalid => raw = quietNaN p

def Accepts (p : Precision) (mode : Mode) (num : Exact) (raw : Raw p) : Prop :=
  match num with
  | .invalid => Quiet p raw
  | _ => Result p mode num raw

theorem finish_iff (valid : (num : Exact).valid) : finish p mode num = raw ↔ Result p mode num raw := by
  cases num <;> first | exact signed_round_iff valid | exact eq_comm

theorem nearest_result (valid : (num : Exact).valid) : Result p .nearest num raw ↔ ResultBits p num raw := by
  cases num with
  | rational =>
    simp only [Result, ResultBits, modeDirection, ← round_iff valid, nearest_eq valid, pack_iff valid]
  | infinity | invalid => rfl

theorem nearest_accepts (valid : (num : Exact).valid) : Accepts p .nearest num raw ↔ Permitted p num raw := by
  cases num <;> first | rfl | exact nearest_result valid

theorem clip_valid (valid : Valid p v) : Valid p (clip p dir v) := by
  unfold clip
  split
  · have := unit_pos p
    unfold Valid top
    dsimp only
    omega
  · exact valid

theorem emits (h : GridResult p s e q v) :
    (unpack p (emit p dir v)).negative = s ∧ ¬ IsNaN p (emit p dir v) := by
  simp only [IsNaN, emit, unpack_encode (clip_valid h.valid)]
  have bound := special_bias p
  have positive := special_pos p
  unfold clip
  split <;> cases h <;> simp only [top, true_and] <;> omega

theorem Rounds.non_nan (h : Rounds p dir s n d t x) : ¬ IsNaN p x := by
  cases h with
  | zero => simp [← nan_iff, decode_zero, Number.isNaN]
  | positive _ _ _ g => exact (emits g).2

theorem Rounds.sign (h : Rounds p dir s n d t x) : (unpack p x).negative = s := by
  cases h with
  | zero z => exact (Rounding.sign (nearest_compatible (Rounds.zero (dir := .nearest) (p := p) (d := d) (t := t) z)))
  | positive _ _ _ g => exact (emits g).1

theorem invalid_iff (valid : (num : Exact).valid) : IsNaN p (finish p mode num) ↔ num = .invalid := by
  cases num with
  | rational s n d t =>
    have good : ¬ IsNaN p (signedRound p mode s n d t) := Rounds.non_nan (round_spec valid)
    simp [finish, good]
  | infinity => simp [finish, ← nan_iff, decode_infinity, Number.isNaN]
  | invalid => simp [finish, ← nan_iff, decode_canonical, Number.isNaN]

theorem finish_accepts (valid : (num : Exact).valid) :
    agrees p (finish p mode num) actual ↔ Accepts p mode num actual := by
  rw [agrees_iff, Admits, invalid_iff valid, finish_iff valid]
  cases num <;> simp [Accepts]

theorem finish_nearest (valid : (num : Exact).valid) :
    finish p .nearest num = raw ↔ ResultBits p num raw := by rw [finish_iff valid, nearest_result valid]

end ViveProofs.Arithmetic.Ambient
