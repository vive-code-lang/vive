-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Floating
import ViveProofs.Arithmetic.Floating.Policy

/-!
# Mathematical evaluation of nested numerical formulas

At each arithmetic operation, its operands are the encodings
produced by the preceding evaluations. Binary arithmetic rounds
the exact result once. Fused multiply-add rounds after the sum
of the exact product and the third operand. `Calculates` admits
a choice of rounding relation, including canonical reference bits
or the permitted quiet-NaN policy. Word casts, bit patterns and
sign reversal have fixed outcomes. `formula_iff` identifies the
reference computation on every operand environment.
-/

namespace ViveProofs.Arithmetic.Floating

open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion (FloatTerm)

abbrev RoundingRule := (p : Precision) → Root → Raw p → Prop

inductive Calculates (round : RoundingRule) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) :
    (p : Precision) → FloatTerm → Raw p → Prop where
  | pattern : Calculates round vars p (.pattern t) (BitVec.ofNat p.width (t.eval vars).toNat)
  | integer (r : round p (.integer (rep.decode (t.eval vars))) bits) : Calculates round vars p (.ofInt rep t) bits
  | neg (arg : Calculates round vars p t a) : Calculates round vars p (.neg t) (encode p (unpack p a).negated)
  | convert (arg : Calculates round vars src t a) (r : round p (.known (operand src a)) bits) :
      Calculates round vars p (.convert src t) bits
  | sqrt (arg : Calculates round vars p t a) (r : round p (root p a) bits) : Calculates round vars p (.sqrt t) bits
  | binary (x : Calculates round vars p s a) (y : Calculates round vars p t b)
      (r : round p (.known (Exact.binary op (operand p a) (operand p b))) bits) :
      Calculates round vars p (.binary op s t) bits
  | fma (x : Calculates round vars p s a) (y : Calculates round vars p t b) (z : Calculates round vars p u c)
      (r : round p (.known (((operand p a).mul (operand p b)).add (operand p c))) bits) :
      Calculates round vars p (.fma s t u) bits

theorem negate_bits (p : Precision) (bits : Raw p) : Vive.IEEE.negate p bits = encode p (unpack p bits).negated := by
  rw [← unpack_negate, encode_unpack]

theorem calculates (t : FloatTerm) (p : Precision) (vars : Vive.Compiler.Correspondence.Lexical.Inputs) :
    Calculates Root.bits vars p t (t.eval vars p) := by
  induction t generalizing p with
  | pattern _ => exact .pattern
  | ofInt _ _ => exact .integer (pack_spec _ _ _ _ _ Nat.zero_lt_one)
  | neg _ ih => rw [FloatTerm.eval, negate_bits]; exact .neg (ih p)
  | convert src _ ih => exact .convert (ih src) ((convert_iff ..).mp rfl)
  | sqrt _ ih => exact .sqrt (ih p) ((sqrt_iff ..).mp rfl)
  | binary op _ _ ix iy => exact .binary (ix p) (iy p) ((binary_iff ..).mp rfl)
  | fma _ _ _ ix iy iz => exact .fma (ix p) (iy p) (iz p) ((fma_iff ..).mp rfl)

theorem Calculates.fixed (h : Calculates Root.bits vars p t bits) : t.eval vars p = bits := by
  induction h with
  | pattern => rfl
  | integer r => exact (pack_iff Nat.zero_lt_one).mpr r
  | neg _ ih => simp only [FloatTerm.eval, ih, negate_bits]
  | convert _ r ih => rw [FloatTerm.eval, ih]; exact (convert_iff ..).mpr r
  | sqrt _ r ih => rw [FloatTerm.eval, ih]; exact (sqrt_iff ..).mpr r
  | binary _ _ r ix iy => rw [FloatTerm.eval, ix, iy]; exact (binary_iff ..).mpr r
  | fma _ _ _ r ix iy iz => rw [FloatTerm.eval, ix, iy, iz]; exact (fma_iff ..).mpr r

theorem formula_iff {t : FloatTerm} : t.eval vars p = bits ↔ Calculates Root.bits vars p t bits :=
  ⟨fun eq => eq ▸ calculates t p vars, Calculates.fixed⟩

theorem Calculates.relax {rule other : RoundingRule} (h : Calculates rule vars p t bits)
    (more : ∀ {p x b}, rule p x b → other p x b) : Calculates other vars p t bits := by
  induction h with
  | pattern => exact .pattern
  | integer r => exact .integer (more r)
  | neg _ ih => exact .neg ih
  | convert _ r ih => exact .convert ih (more r)
  | sqrt _ r ih => exact .sqrt ih (more r)
  | binary _ _ r ix iy => exact .binary ix iy (more r)
  | fma _ _ _ r ix iy iz => exact .fma ix iy iz (more r)

theorem Calculates.allowed (h : Calculates Root.bits vars p t bits) : Calculates Root.permitted vars p t bits :=
  h.relax Root.allows

end ViveProofs.Arithmetic.Floating
