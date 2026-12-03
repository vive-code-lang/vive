-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import ViveProofs.Arithmetic.Floating.Arithmetic
import ViveProofs.Arithmetic.Floating.SquareRoot

/-!
# VC-007 · Floating-point instruction contracts

`Instruction` relates operands to their mathematical prediction.
A fixed prediction covers refusal, word extraction, bit construction
and negation. An arithmetic prediction specifies exact signed arithmetic
or a square root before rounding. Its two result predicates express
the deterministic reference and the language's quiet-NaN choice.

The operand relations are parameters so a register frame, a source
environment or a native argument row can provide the values.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference

/-- Word-to-bits interchange rejects a word outside the destination width. -/
def fromBits (p : Precision) (word : UInt64) : Option Value :=
  if word.toNat < 2 ^ p.width then some (.fp p (BitVec.ofNat p.width word.toNat)) else none

theorem fromBits_refuses (p : Precision) (word : UInt64) :
    fromBits p word = none ↔ p = .binary32 ∧ 2 ^ 32 ≤ word.toNat := by
  have := word.toNat_lt
  cases p <;> unfold fromBits <;> simp [Precision.width, Precision.exponentBits, Precision.fractionBits]
  omega

theorem fromBits_iff (p : Precision) (word : UInt64) (a : Raw p) :
    fromBits p word = some (.fp p a) ↔ a.toNat = word.toNat := by
  unfold fromBits
  split
  · rename_i fits
    constructor
    · intro h
      have eq : BitVec.ofNat p.width word.toNat = a := by simpa using h
      rw [← eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    · intro h
      simp [← h]
  · have := a.isLt
    constructor <;> intro h <;> first | contradiction | omega

theorem word_exact (p : Precision) (a : Raw p) : a.toNat.toUInt64.toNat = a.toNat := by
  have h := a.isLt
  have bits : p.width ≤ 64 := by cases p <;> decide
  have hi : a.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) bits)
  simp
  omega

/-- Bit interchange transports every encoding including signaling NaNs. -/
theorem bits_roundtrip (p : Precision) (a : Raw p) :
    fromBits p a.toNat.toUInt64 = some (.fp p a) :=
  (fromBits_iff ..).mpr (word_exact ..).symm

inductive Prediction where
  | fixed (v : Option Value)
  | rounded (p : Precision) (x : Root)

def Prediction.valid : Prediction → Prop
  | .fixed _ => True
  | .rounded p x => x.valid p

def Prediction.reference (pred : Prediction) (v : Option Value) : Prop :=
  match pred with
  | .fixed x => v = x
  | .rounded p x => ∃ a, v = some (.fp p a) ∧ x.bits p a

def Prediction.permitted (pred : Prediction) (v : Option Value) : Prop :=
  match pred with
  | .fixed x => v = x
  | .rounded p x => ∃ a, v = some (.fp p a) ∧ x.permitted p a

def Prediction.rounds : Prediction → Bool
  | .fixed _ => false
  | .rounded .. => true

theorem Prediction.unique (v : Prediction.valid pred) (ref : pred.reference a) (other : pred.reference b) :
    a = b := by
  cases pred with
  | fixed => exact ref.trans other.symm
  | rounded =>
    obtain ⟨x, rfl, hx⟩ := ref
    obtain ⟨y, rfl, hy⟩ := other
    rw [(Root.bits_iff hx v).mpr hy]

def observes (arithmetic : Bool) (ref actual : Option Value) : Prop :=
  if arithmetic then ∃ p a b, ref = some (.fp p a) ∧ actual = some (.fp p b) ∧ agrees p a b
  else ref = actual

theorem Prediction.observes_iff (v : Prediction.valid pred) (ref : pred.reference a) :
    observes pred.rounds a b ↔ pred.permitted b := by
  cases pred with
  | fixed x =>
    change a = x at ref
    rw [ref]
    exact eq_comm
  | rounded p root =>
    obtain ⟨x, rfl, hx⟩ := ref
    constructor
    · rintro ⟨q, y, z, e, act, ok⟩
      cases Option.some.inj e
      exact ⟨z, act, (Root.agreement hx v).mp ok⟩
    · rintro ⟨z, act, ok⟩
      exact ⟨_, x, z, rfl, act, (Root.agreement hx v).mpr ok⟩

variable {S W : Type} {word : W → UInt64 → Prop} {fp : (p : Precision) → S → Raw p → Prop}

/-- The IEEE scalar instructions, including bit interchange and sign change. -/
def floating : ScalarOp S W → Bool
  | .fromBits .. | .bits .. | .ofWord .. | .convert .. | .neg .. | .sqrt .. | .binary .. | .fma .. => true
  | _ => false

/-- The operand relations select the mathematical result before a destination is written. -/
inductive Instruction (word : W → UInt64 → Prop) (fp : (p : Precision) → S → Raw p → Prop) :
    ScalarOp S W → Prediction → Prop where
  | fromBits (a : word i w) : Instruction word fp (.fromBits p i) (.fixed (fromBits p w))
  | bits (a : fp p i x) : Instruction word fp (.bits p i) (.fixed (some (.word x.toNat.toUInt64)))
  | ofWord (a : word i w) : Instruction word fp (.ofWord p i) (.rounded p (.known (.rational false w.toNat 1 0)))
  | convert (a : fp p i x) : Instruction word fp (.convert p q i) (.rounded q (.known (operand p x)))
  | neg (a : fp p i x) : Instruction word fp (.neg p i) (.fixed (some (.fp p (encode p (unpack p x).negated))))
  | sqrt (a : fp p i x) : Instruction word fp (.sqrt p i) (.rounded p (root p x))
  | binary (a : fp p i x) (b : fp p j y) : Instruction word fp (.binary p op i j)
      (.rounded p (.known (Exact.binary op (operand p x) (operand p y))))
  | fma (a : fp p i x) (b : fp p j y) (c : fp p k z) : Instruction word fp (.fma p i j k)
      (.rounded p (.known (((operand p x).mul (operand p y)).add (operand p z))))

theorem Instruction.isFloating (input : Instruction word fp op pred) : floating op := by
  cases input <;> rfl

theorem Instruction.valid (input : Instruction word fp op pred) : pred.valid := by
  cases input <;> first
    | exact True.intro
    | exact Nat.zero_lt_one
    | exact operand_valid ..
    | exact root_valid ..
    | exact Exact.binary_valid (operand_valid ..) (operand_valid ..)
    | exact Exact.add_valid (Exact.mul_valid (operand_valid ..) (operand_valid ..)) (operand_valid ..)

theorem Instruction.rounds (input : Instruction word fp op pred) : op.arithmetic = pred.rounds := by
  cases input <;> rfl

theorem Instruction.observes_iff (input : Instruction word fp op pred) (ref : pred.reference a) :
    observes op.arithmetic a b ↔ pred.permitted b := by
  rw [input.rounds]
  exact Prediction.observes_iff input.valid ref

/-- The only refusal is conversion from a word with bits above bit 31
    to the raw binary32 representation. -/
theorem Instruction.refusal (input : Instruction word fp op pred) (ref : pred.reference none) :
    ∃ i w, op = .fromBits .binary32 i ∧ word i w ∧ 2 ^ 32 ≤ w.toNat := by
  cases input with
  | fromBits a =>
    obtain ⟨rfl, h⟩ := (fromBits_refuses ..).mp ref.symm
    exact ⟨_, _, rfl, a, h⟩
  | neg | bits => contradiction
  | ofWord | convert | sqrt | binary | fma => obtain ⟨_, no, _⟩ := ref; contradiction

end ViveProofs.Arithmetic.Floating
