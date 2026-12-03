-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Operands
import ViveProofs.Arithmetic.Ambient.Arithmetic
import ViveProofs.Arithmetic.Ambient.SquareRoot
import ViveProofs.Arithmetic.Ambient.Integral
import ViveProofs.Arithmetic.Ambient.Comparison
import ViveProofs.Arithmetic.Floating.Policy

/-!
# The representation of a returned ambient primitive

The mathematical answer describes the exact rational, radical,
integral or predicate result before transport. Floating results allow
quiet NaN payloads after invalid arithmetic. Input conversion from
an integer, comparisons and checked integer results have unique
representations. The executable check accepts exactly the specified
results in the selected ambient mode.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient
open Floating (operand)

def answer (mode : Mode) : Event → UInt64
  | .fromInt p _ n => wordBits (fromInteger p mode n)
  | .convert src dst x => wordBits (changePrecision src dst mode x)
  | .binary p op x y => wordBits (binary p mode op x y)
  | .compare p op x y => compare p op x y
  | .fma p x y z => wordBits (fused p mode x y z)
  | .sqrt p x => wordBits (sqrt p mode x)
  | .rint p x => wordBits (rint p mode x)
  | .truncate _ _ _ v => v

def encodes (p : Precision) (rule : Raw p → Prop) (wire : UInt64) :=
  wire.toNat < 2^p.width ∧ rule (bits p wire)

def Answer (mode : Mode) (event : Event) (wire : UInt64) :=
  match event with
  | .fromInt p _ n => encodes p (Rounds p (modeDirection mode (n < 0)) (n < 0) n.natAbs 1 0) wire
  | .convert src dst x => encodes dst (Accepts dst mode (operand src x)) wire
  | .binary p op x y => encodes p (Accepts p mode (exactBinary mode op (operand p x) (operand p y))) wire
  | .compare p op x y => wire = if Test op (Order.atBits p x) (Order.atBits p y) then 1 else 0
  | .fma p x y z => encodes p (Accepts p mode (exactFused mode (operand p x) (operand p y) (operand p z))) wire
  | .sqrt p x => encodes p (RootAccepts p mode (Floating.root p x)) wire
  | .rint p x => encodes p (RintAccepts p mode x) wire
  | .truncate _ _ _ v => wire = v

def matchesPort (ref wire : UInt64) : Port → Bool
  | .word => wire == ref
  | .fp p => wire.toNat < 2^p.width && agrees p (bits p ref) (bits p wire)

def check (mode : Mode) (e : Event) (wire : UInt64) := matchesPort (answer mode e) wire e.output

private theorem fromInteger_accepts (p : Precision) (mode : Mode) (n : Int) (x : Raw p) :
    agrees p (fromInteger p mode n) x ↔ Rounds p (modeDirection mode (n < 0)) (n < 0) n.natAbs 1 0 x :=
  finish_accepts (num := integer n) Nat.zero_lt_one

theorem check_iff (mode : Mode) (e : Event) (v : UInt64) : check mode e v ↔ Answer mode e v := by
  cases e <;> simp only [check, answer, Event.output, matchesPort, Answer, encodes, bits_word,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fromInteger_accepts, changePrecision_permits,
    binary_permits, fused_permits, compare_eq, sqrt_permits, rint_permits]

theorem Answer.returns (h : Answer mode e v) : e.returns v := by
  cases e <;> first | exact h.1 | exact h | skip
  simp only [Answer] at h
  split at h <;> first | exact Or.inr h | exact Or.inl h

private theorem finish_correct (valid : (num : Floating.Exact).valid) :
    Accepts p mode num (finish p mode num) := by
  cases num with
  | rational => exact round_spec valid
  | infinity => rfl
  | invalid => exact Floating.canonical_quiet p

private theorem root_correct (valid : (r : Floating.Root).valid p) :
    RootAccepts p mode r (finishRoot p mode r) := by
  cases r with
  | known => exact finish_correct valid
  | radical => exact radical_spec valid.2 valid.1

private theorem integral_correct (p : Precision) (mode : Mode) (x : Raw p) : RintAccepts p mode x (rint p mode x) := by
  by_cases nan : Floating.IsNaN p x
  · have := (Floating.nan_iff p x).mpr nan
    cases h : decode p x <;> simp [h, Number.isNaN] at this
    refine Or.inl ⟨nan,?_⟩
    simpa [rint,h] using Floating.canonical_quiet p
  · exact Or.inr ⟨nan,(rint_iff ..).mp rfl⟩

private theorem carries (x : Raw p) (yes : rule x) : encodes p rule (wordBits x) := by
  rw [encodes,wordBits_nat,bits_word]
  exact ⟨x.isLt,yes⟩

theorem canonical (mode : Mode) (e : Event) : Answer mode e (answer mode e) := by
  cases e with
  | fromInt => exact carries _ (round_spec Nat.zero_lt_one)
  | convert => exact carries _ (finish_correct (Floating.operand_valid ..))
  | binary p op x y =>
    exact carries _ (finish_correct (exactBinary_valid mode op (Floating.operand_valid ..) (Floating.operand_valid ..)))
  | compare => exact compare_eq ..
  | fma =>
    exact carries _ (finish_correct (exactFused_valid mode (Floating.operand_valid ..) (Floating.operand_valid ..)
      (Floating.operand_valid ..)))
  | sqrt => exact carries _ (root_correct (Floating.root_valid ..))
  | rint => exact carries _ (integral_correct ..)
  | truncate => rfl

end ViveProofs.Arithmetic.Ambient
