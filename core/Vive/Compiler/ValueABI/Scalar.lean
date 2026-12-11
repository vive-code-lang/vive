-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types
import Vive.Core.IR.Word

/-!
# Flat word carriers (S-RECORD-006, S-NUMERIC-011)

A declaration fixes the sense of every scalar leaf. A domain with a
negative lower bound interprets its word as a signed two's-complement
integer. A nonnegative domain uses the entire unsigned range. Toggling
bit 63 in the signed case gives a key ordered by the mathematical value.
-/

namespace Vive.Compiler.ValueABI

open Vive.Core.IR (Cmp)
abbrev Domain := Vive.Surface.NumericDomain
abbrev Words := Nat → UInt64
def sign : UInt64 := UInt64.ofNat (2^63)

def decode (d : Domain) (word : UInt64) : Int :=
  if d.lower < 0 ∧ 2^63 ≤ word.toNat then (word.toNat : Int) - 2^64 else word.toNat

def fits (d : Domain) (w : UInt64) := d.lower ≤ decode d w ∧ decode d w ≤ d.upper

def representable (d : Domain) : Prop :=
  -(2^63) ≤ d.lower ∧ d.lower ≤ d.upper ∧ d.upper < (if d.lower < 0 then 2^63 else 2^64)

instance (d : Domain) : Decidable (representable d) := by unfold representable; infer_instance

def boolean : Domain := .interval 0 1

theorem boolean_iff (w : UInt64) : fits boolean w ↔ w = 0 ∨ w = 1 := by
  simp [fits,decode,boolean,Surface.NumericDomain.lower,Surface.NumericDomain.upper,← UInt64.toNat_inj]
  omega

def bias (d : Domain) : Int := if d.lower < 0 then 2^63 else 0
def key (d : Domain) (w : UInt64) := if d.lower < 0 then w ^^^ sign else w

theorem toggle (w : UInt64) :
    (w ^^^ sign).toNat = if w.toNat < 2^63 then w.toNat + 2^63 else w.toNat - 2^63 := by
  have top : sign.toNat = 2^63 := by simp [sign]
  rw [UInt64.toNat_xor, top]
  have high := Nat.xor_div_two_pow (a := w.toNat) (b := 2^63) (n := 63)
  have low := Nat.xor_mod_two_pow (a := w.toNat) (b := 2^63) (n := 63)
  have bound := w.toNat_lt
  simp only [Nat.mod_self, Nat.xor_zero] at low
  split
  · have part : w.toNat / 2^63 = 0 := by omega
    rw [part,Nat.zero_xor] at high
    omega
  · have part : w.toNat / 2^63 = 2^63 / 2^63 := by omega
    rw [part,Nat.xor_self] at high
    omega

theorem key_value (d : Domain) (w : UInt64) :
    ((key d w).toNat : Int) = decode d w + bias d := by
  by_cases signed : d.lower < 0
  · simp only [decode, bias, key, signed, ↓reduceIte, true_and,toggle]
    split <;> split <;> omega
  · simp [decode,bias,key,signed]

/-- The preflight reads only raw argument words and literal bounds.
Biased temporaries are private to the worker. -/
inductive Atom where
  | word (index : Nat)
  | biased (index : Nat)
  | constant (w : UInt64)
  deriving DecidableEq, Repr

def Atom.get (words : Words) : Atom → UInt64
  | .word i => words i
  | .biased i => words i ^^^ sign
  | .constant w => w

structure Test where
  op : Cmp
  a : Atom
  b : Atom
  deriving DecidableEq, Repr

def Test.run (t : Test) (words : Words) := t.op.eval (t.a.get words) (t.b.get words)

/-- Ordered conjunction and tag selection short-circuit checks. -/
inductive Plan where
  | skip
  | require (test : Test)
  | both (l r : Plan)
  | select (test : Test) (yes no : Plan)
  deriving Repr

def Plan.run (words : Words) : Plan → Bool
  | .skip => true
  | .require t => t.run words
  | .both l r => l.run words && r.run words
  | .select t y n => if t.run words then y.run words else n.run words

private def lower (k : Atom) (bound : Int) : Plan :=
  if bound = 0 then .skip else .require ⟨.le, .constant bound.toNat.toUInt64, k⟩

private def upper (k : Atom) (bound : Int) : Plan :=
  if bound = 2^64 - 1 then .skip else .require ⟨.le, k, .constant bound.toNat.toUInt64⟩

def scalar (i : Nat) (d : Domain) : Plan :=
  let k := if d.lower < 0 then Atom.biased i else Atom.word i
  .both (lower k (d.lower + bias d)) (upper k (d.upper + bias d))

private theorem lower_iff {a : Int} (valid : 0 ≤ a ∧ a < 2^64) :
    (lower k a).run w ↔ a ≤ ((k.get w).toNat : Int) := by
  unfold lower
  split
  · simp [Plan.run,‹a = 0›]
  · simp only [Plan.run,Test.run,Cmp.eval,Atom.get,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
    omega

private theorem upper_iff {b : Int} (valid : 0 ≤ b ∧ b < 2^64) :
    (upper k b).run w ↔ ((k.get w).toNat : Int) ≤ b := by
  have top := (k.get w).toNat_lt
  unfold upper
  split
  · simp [Plan.run]
    omega
  · simp only [Plan.run,Test.run,Cmp.eval,Atom.get,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat']
    omega

theorem scalar_iff (valid : representable d) : (scalar i d).run w ↔ fits d (w i) := by
  have bounds : 0 ≤ d.lower + bias d ∧ d.lower + bias d < 2^64 ∧
      0 ≤ d.upper + bias d ∧ d.upper + bias d < 2^64 := by
    unfold representable at valid
    unfold bias
    split <;> split at valid <;> omega
  have same : (if d.lower < 0 then Atom.biased i else Atom.word i).get w = key d (w i) := by
    unfold key
    split <;> rfl
  rw [scalar, Plan.run, Bool.and_eq_true,lower_iff ⟨bounds.1,bounds.2.1⟩,upper_iff bounds.2.2,same,key_value]
  unfold fits
  omega

end Vive.Compiler.ValueABI
