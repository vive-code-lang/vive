-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.Resident.Stable.RunEnd.Code

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace RunIndices

def code : List Instr :=
  [.step (.set 7 (.reg 1)) 1 1,
   .step (.set 8 (.reg 2)) 2 2,
   .step (.set 9 (.reg 3)) 3 3,
   .step (.set 4 (.reg 1)) 4 4,
   .step (.bin .sub 5 (.reg 2) (.lit 1)) 5 5,
   .step (.cmp .lt (.reg 4) (.reg 2)) 6 11,
   .step (.select .eq 6 (.reg 3) (.lit 1) (.reg 5) (.reg 4)) 7 7,
   .step (.store 0 (.reg 4) (.reg 6)) 8 12,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 9 9,
   .step (.bin .sub 5 (.reg 5) (.lit 1)) 10 10,
   .jump 5,
   .ret true,
   .ret false]

abbrev Layout (q : CheckedProc) := Body q code 6

def args (xs : Indices) (lo hi : Nat) (back : Bool) : Slots :=
  #[xs.slot,reg lo,reg hi,word (RunEnd.bit back)]

def base (xs : Indices) (lo hi : Nat) (back : Bool) (s : Bank) :=
  (((s.set 0 xs.slot).set 1 (reg lo)).set 2 (reg hi)).put 3 (RunEnd.bit back)

def state (xs : Indices) (lo hi : Nat) (back : Bool) (i : Nat) (rev : UInt64) (s : Bank) :=
  ((base xs lo hi back s).set 4 (reg i)).put 5 rev

abbrev index_ := NaturalRun.position

structure Filling (start output : Indices) (back : Bool) (lo hi k : Nat) : Prop where
  changed : Indices.Changed lo hi start output
  values : ∀ i, In lo k i → output.map i = index_ lo hi back i

theorem Filling.start : Filling xs xs back lo hi lo := ⟨.refl,by intro _ p; unfold In at p; omega⟩

theorem Filling.update (h : Filling xs ys back lo hi k) (inside : In lo hi k) (size : hi ≤ xs.size)
    (fit : hi < UInt64.size) : Filling xs (ys.write k (index_ lo hi back k)) back lo hi (k+1) := by
  refine ⟨h.changed.trans (.write inside),?_⟩
  intro i p
  by_cases eq : i = k
  · subst i
    apply ys.at_write
    · rw [h.changed.size]; exact Nat.lt_of_lt_of_le inside.2 size
    · exact Nat.lt_trans (NaturalRun.position_in inside).2 fit
  · rw [ys.kept (Ne.symm eq)]
    exact h.values i (by unfold In at *; omega)

theorem Filling.full (h : Filling xs ys back lo hi hi) (r : NaturalRun.Chain ord data back lo hi) :
    Run (original ord data) ys.map lo hi :=
  (NaturalRun.order r).congr h.values

def result (xs : Indices) (lo hi : Nat) (back : Bool) (m : Memory) : Post := fun ok out next =>
  ∃ ys, ok = true ∧ out = args ys lo hi back ∧ next = m ∧ Filling xs ys back lo hi hi

def Counts (lo hi i : Nat) (rev : UInt64) := i < hi → rev = (index_ lo hi true i).toUInt64

theorem Counts.start : Counts lo hi lo (hi.toUInt64 - 1) := by
  intro h
  have same := word_sub (show 1 ≤ hi by omega)
  simpa [index_,NaturalRun.position] using same

theorem Counts.next (h : Counts lo hi i rev) (low : lo ≤ i) : Counts lo hi (i+1) (rev - 1) := by
  intro upper
  rw [h (by omega)]
  have pos : 1 ≤ index_ lo hi true i := by simp [index_,NaturalRun.position]; omega
  have less : index_ lo hi true i - 1 = index_ lo hi true (i+1) := by simp [index_,NaturalRun.position]; omega
  exact (word_sub pos).trans (congrArg Nat.toUInt64 less)

end RunIndices

end ViveProofs.Libraries.Resident.Stable
