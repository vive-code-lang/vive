-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Integer
import ViveProofs.Arithmetic.Floating.ExactGrid

/-! S-TOOL-001 uses decimal strings above the binary64 safe-integer boundary.
    Exactness below that boundary is stated on the actual IEEE reference decoder. -/

namespace ViveProofs.Wire.Binary64
open Vive.IEEE

/-- The signed integer equals the decoded significand times its power of two.
    Cross-multiplication keeps the statement exact for negative scales. -/
def Exact (n : Int) : Number → Prop
  | .finite negative m scale =>
    (n = 0 ∨ negative = decide (n < 0)) ∧
    n.natAbs * 2^(-scale).toNat = m * 2^scale.toNat
  | _ => False

/-- Convert a whole number with the reference round-to-nearest, ties-to-even
    binary64 packer and inspect the resulting IEEE fields. -/
def read (n : Int) : Number :=
  decode .binary64 (pack .binary64 (decide (n < 0)) n.natAbs 1 0)

theorem small_exact (h : Small n) : Exact n (read n) := by
  have fits : n.natAbs < 2 * Precision.binary64.unit := by
    change n.natAbs < 2^53
    unfold Small at h
    omega
  obtain ⟨m,k,decoded,eq⟩ := Arithmetic.Floating.decode_pack_small_nat .binary64 (decide (n < 0)) fits
  unfold read
  rw [decoded]
  exact ⟨.inr rfl, eq⟩

/-- An integer survives the applicable conversion, either to a binary64
    number or from its canonical decimal text. -/
def Recovers (n : Int) : Lean.Json → Prop
  | .num x => x.exponent = 0 ∧ x.mantissa = n ∧ Exact n (read x.mantissa)
  | .str text => Decimal n text ∧ text.toInt? = some n
  | _ => False

theorem recovers (encoded : Integer n v) : Recovers n v := by
  cases encoded with
  | number small => exact ⟨rfl, rfl, small_exact small⟩
  | text _ digits => exact ⟨digits, digits.parse⟩

theorem emitted_exact (n : Int) : Recovers n (Vive.Surface.Driver.integerJson n) :=
  recovers ((integerJson_iff ..).2 rfl)

end ViveProofs.Wire.Binary64
