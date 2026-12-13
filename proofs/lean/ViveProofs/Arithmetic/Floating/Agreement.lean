-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Formula

/-!
# Stability of nested arithmetic across quiet-NaN choices

An exact pair of encodings agrees bit for bit. Two distinct
results of one permitted formula are both quiet NaNs. The
relation preserves the mathematical operands of subsequent
arithmetic and of square root. Sign reversal carries its
input distinction through to its result. A literal, imported
pattern or other fixed input keeps every bit, including a
signaling NaN. This establishes the result classification for
an arbitrary nesting of conversions and arithmetic.
-/

namespace ViveProofs.Arithmetic.Floating

open Vive.IEEE (Precision Raw decode)
open Vive.Compiler.Correspondence.Conversion (FloatTerm)
variable {p : Precision} {a b c : Raw p}

abbrev Similar (p : Precision) (a b : Raw p) := a = b ∨ (Quiet p a ∧ Quiet p b)

theorem Similar.same : Similar p a a := .inl rfl

theorem Similar.symm (h : Similar p a b) : Similar p b a :=
  h.elim (fun eq => .inl eq.symm) (fun both => .inr ⟨both.2,both.1⟩)

theorem Similar.trans (h : Similar p a b) (k : Similar p b c) : Similar p a c := by
  rcases h with rfl|both
  · exact k
  rcases k with rfl|others
  · exact .inr both
  · exact .inr ⟨both.1,others.2⟩

theorem Quiet.meaning (q : Quiet p a) : operand p a = .invalid ∧ root p a = .known .invalid := by
  have nan := (nan_iff p a).mpr q.1
  rw [operand_eq, root, ← decode_eq]
  cases e : decode p a <;> rw [e] at nan <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem Similar.meaning (h : Similar p a b) : operand p a = operand p b ∧ root p a = root p b := by
  rcases h with rfl | ⟨x,y⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨x.meaning.1.trans y.meaning.1.symm, x.meaning.2.trans y.meaning.2.symm⟩

theorem Quiet.flipped (q : Quiet p a) : Quiet p (Vive.IEEE.negate p a) := by
  simpa only [Quiet, IsNaN, unpack_negate, Fields.negated] using q

theorem Similar.flip (h : Similar p a b) : Similar p (Vive.IEEE.negate p a) (Vive.IEEE.negate p b) := by
  rcases h with rfl|⟨x,y⟩
  · exact .same
  · exact .inr ⟨x.flipped,y.flipped⟩

theorem Root.admits (h : Root.bits p x a) (valid : x.valid p) : x.permitted p b ↔ Admits p a b :=
  (Root.agreement h valid).symm.trans (agrees_iff p a b)

theorem Root.similar (ref : Root.bits p x a) (valid : x.valid p) (got : x.permitted p b) : Similar p a b := by
  rcases (Root.admits ref valid).mp got with ⟨nan,q⟩|⟨_,eq⟩
  · rcases (Root.admits ref valid).mp (Root.allows ref) with ⟨_,r⟩|⟨bad,_⟩
    · exact .inr ⟨r,q⟩
    · contradiction
  · exact .inl eq

theorem Calculates.similar (allowed : Calculates Root.permitted vars p t bits) : Similar p (t.eval vars p) bits := by
  induction allowed with
  | pattern => exact .same
  | integer r => exact .inl ((pack_iff Nat.zero_lt_one).mpr r)
  | neg _ ih => rw [← negate_bits]; exact ih.flip
  | convert _ r ih =>
    rw [← ih.meaning.1] at r
    exact Root.similar (x := .known _) (convert_spec ..) (operand_valid ..) r
  | sqrt _ r ih =>
    rw [← ih.meaning.2] at r
    exact Root.similar (sqrt_spec ..) (root_valid ..) r
  | binary _ _ r ix iy =>
    rw [← ix.meaning.1, ← iy.meaning.1] at r
    exact Root.similar (x := .known _) (binary_spec ..) (Exact.binary_valid (operand_valid ..) (operand_valid ..)) r
  | fma _ _ _ r ix iy iz =>
    rw [← ix.meaning.1, ← iy.meaning.1, ← iz.meaning.1] at r
    exact Root.similar (x := .known _) (fma_spec ..) (Exact.add_valid (Exact.mul_valid (operand_valid ..) (operand_valid ..)) (operand_valid ..)) r

theorem Calculates.agree (h : Calculates Root.permitted vars p t a) (k : Calculates Root.permitted vars p t b) : Similar p a b :=
  h.similar.symm.trans k.similar

end ViveProofs.Arithmetic.Floating
