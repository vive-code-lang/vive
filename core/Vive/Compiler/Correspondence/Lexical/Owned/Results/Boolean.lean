-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Format

/-!
# Word operations on canonical booleans

The two possible words determine all four operations on a pair
of Boolean operands. Check that each result lies in the desired
domain before using the Boolean input profiles.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

theorem bits (bound : Domain.boolean.contains w) : w = 0 ∨ w = 1 := by
  rw [Domain.between] at bound
  have le : w.toNat ≤ 1 := by simpa [Domain.boolean,Domain.carrier,UInt64.le_iff_toNat_le] using bound.2
  have cases_ : w.toNat = 0 ∨ w.toNat = 1 := by omega
  rcases cases_ with h | h
  · left; exact UInt64.toNat_inj.mp h
  · right; exact UInt64.toNat_inj.mp h

def BooleanTable (op : Core.IR.Bin) (d : Domain) :=
  d.contains (op.eval 0 0) ∧ d.contains (op.eval 0 1) ∧ d.contains (op.eval 1 0) ∧ d.contains (op.eval 1 1)

instance : Decidable (BooleanTable op d) := by unfold BooleanTable; infer_instance

theorem BooleanTable.operands (table : BooleanTable op d) (x : Domain.boolean.contains a) (y : Domain.boolean.contains b) :
    d.contains (op.eval a b) := by
  obtain ⟨_,_,_,_⟩ := table
  rcases bits x with rfl | rfl <;> rcases bits y with rfl | rfl <;> assumption

theorem BooleanTable.word {u v : Atom} (table : BooleanTable op d) (x : (Kind.word .boolean).holds θ (u.value env))
    (y : (Kind.word .boolean).holds θ (v.value env)) : (Kind.word d).holds θ ((Atom.binary op u v).value env) := by
  obtain ⟨a,h,lower⟩ := x
  obtain ⟨b,k,upper⟩ := y
  exact ⟨_,by simp [Atom.value,h,k],table.operands lower upper⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results
