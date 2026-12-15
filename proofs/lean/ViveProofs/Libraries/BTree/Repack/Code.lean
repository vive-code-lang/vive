-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Partition
import ViveProofs.Libraries.BTree.Traversal.Bank

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

/-- The two unused remainders share register 41. Register 42
    holds the next handle in the backward slot chain. -/
def code : List Instr :=
  [.step (.set 42 (.reg 2)) 1 1,
   .step (.set 7 (.lit 1)) 2 2,
   .step (.bin .mul 8 (.reg 7) (.lit 10)) 3 3,
   .step (.cmp .le (.reg 8) (.reg 3)) 4 6,
   .step (.bin .mul 7 (.reg 7) (.lit 10)) 5 5,
   .jump 2,
   .step (.set 5 (.lit 20)) 7 7,
   .step (.set 6 (.lit 40)) 8 8,
   .step (.set 9 (.reg 5)) 9 9,
   .step (.set 10 (.reg 3)) 10 10,
   .step (.set 11 (.lit 0)) 11 11,
   .step (.cmp .eq (.reg 7) (.lit 1)) 12 43,
   .step (.store 0 (.reg 9) (.reg 10)) 13 78,
   .step (.bin .add 12 (.reg 9) (.lit 10)) 14 14,
   .step (.store 0 (.reg 12) (.lit 0)) 15 78,
   .step (.cmp .eq (.reg 10) (.lit 0)) 26 16,
   .step (.bin .sub 13 (.reg 42) (.lit 1)) 17 17,
   .step (.scalar 14 (.wordOfBool 4)) 18 18,
   .step (.cmp .lt (.lit 0) (.reg 14)) 19 21,
   .step (.set 42 (.reg 13)) 20 20,
   .jump 22,
   .step (.load 42 1 (.reg 13)) 22 78,
   .step (.bin .add 15 (.reg 9) (.reg 10)) 23 23,
   .step (.store 0 (.reg 15) (.reg 13)) 24 78,
   .step (.bin .sub 10 (.reg 10) (.lit 1)) 25 25,
   .jump 15,
   .step (.cmp .eq (.reg 11) (.lit 0)) 27 28,
   .ret true,
   .step (.bin .sub 16 (.reg 42) (.lit 1)) 29 29,
   .step (.scalar 17 (.wordOfBool 4)) 30 30,
   .step (.cmp .lt (.lit 0) (.reg 17)) 31 33,
   .step (.set 42 (.reg 16)) 32 32,
   .jump 34,
   .step (.load 42 1 (.reg 16)) 34 78,
   .step (.store 0 (.reg 11) (.reg 16)) 35 78,
   .step (.bin .add 18 (.reg 11) (.lit 9)) 36 36,
   .step (.load 9 0 (.reg 18)) 37 78,
   .step (.load 10 0 (.reg 9)) 38 78,
   .step (.bin .add 19 (.reg 9) (.lit 1)) 39 39,
   .step (.load 7 0 (.reg 19)) 40 78,
   .step (.bin .add 20 (.reg 9) (.lit 2)) 41 41,
   .step (.load 11 0 (.reg 20)) 42 78,
   .jump 11,
   .step (.select .eq 21 (.reg 9) (.reg 5) (.lit 2) (.lit 5)) 44 44,
   .step (.divmod 23 41 (.reg 10) (.reg 7)) 45 78,
   .step (.bin .add 24 (.reg 23) (.lit 1)) 46 46,
   .step (.select .lt 22 (.reg 24) (.reg 21) (.reg 21) (.reg 24)) 47 47,
   .step (.bin .sub 25 (.reg 22) (.lit 1)) 48 48,
   .step (.store 0 (.reg 9) (.reg 25)) 49 78,
   .step (.bin .sub 26 (.reg 10) (.reg 25)) 50 50,
   .step (.divmod 27 28 (.reg 26) (.reg 22)) 51 78,
   .step (.divmod 7 41 (.reg 7) (.lit 10)) 52 52,
   .step (.set 29 (.reg 25)) 53 53,
   .step (.set 31 (.lit 0)) 54 54,
   .step (.cmp .lt (.reg 31) (.reg 25)) 55 71,
   .step (.set 30 (.reg 31)) 56 56,
   .step (.bin .add 32 (.reg 9) (.lit 10)) 57 57,
   .step (.bin .add 33 (.reg 32) (.reg 31)) 58 58,
   .step (.store 0 (.reg 33) (.reg 6)) 59 78,
   .step (.select .lt 34 (.reg 31) (.reg 28) (.lit 1) (.lit 0)) 60 60,
   .step (.bin .add 35 (.reg 27) (.reg 34)) 61 61,
   .step (.store 0 (.reg 6) (.reg 35)) 62 78,
   .step (.bin .add 36 (.reg 6) (.lit 1)) 63 63,
   .step (.store 0 (.reg 36) (.reg 7)) 64 78,
   .step (.bin .add 37 (.reg 6) (.lit 2)) 65 65,
   .step (.store 0 (.reg 37) (.reg 11)) 66 78,
   .step (.bin .add 38 (.reg 9) (.lit 1)) 67 67,
   .step (.bin .add 11 (.reg 38) (.reg 31)) 68 68,
   .step (.bin .add 6 (.reg 6) (.lit 20)) 69 69,
   .step (.bin .add 31 (.reg 31) (.lit 1)) 70 70,
   .jump 54,
   .step (.bin .add 39 (.reg 9) (.lit 10)) 72 72,
   .step (.bin .add 40 (.reg 39) (.reg 25)) 73 73,
   .step (.store 0 (.reg 40) (.reg 6)) 74 78,
   .step (.set 9 (.reg 6)) 75 75,
   .step (.set 10 (.reg 27)) 76 76,
   .step (.bin .add 6 (.reg 6) (.lit 20)) 77 77,
   .jump 11,
   .ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 36)
def inspect (q : CheckedProc) := body? q code 36

/-- The saved chain and dense order both enumerate slots from
    last to first. Zero terminates the chain. -/
def previous (v : Store) (i : Nat) := if i=0 then 0 else v.slot (i-1)+1

theorem previous_next (v : Store) (i : Nat) : previous v (i+1) = v.slot i+1 := by simp [previous]
theorem previous_fit (v : Store) (low : i ≤ v.n) : previous v i < UInt64.size := by
  cases i with
  | zero => change 0 < UInt64.size; decide
  | succ i =>
    have := v.inside (show i < v.n by omega)
    have := v.width
    rw [previous_next]
    omega

structure Source where
  data : Store
  links : Indices
  dense : Bool
  read : ∀ i, i < data.n →
    if dense then data.slot i = previous data i
    else data.slot i < links.size ∧ links.map (data.slot i) = previous data i

namespace Source

def args (x : Source) (w : Indices) (root top : UInt64) :=
  #[w.slot,x.links.slot,reg (previous x.data x.data.n),reg x.data.n,reg x.dense.toNat,word root,word top]

def inputs (x : Source) (w : Indices) (root top : UInt64) (s : Bank) :=
  let s := (((s.set 0 w.slot).set 1 x.links.slot).set 2 (reg (previous x.data x.data.n))).set 3 (reg x.data.n)
  ((s.set 4 (reg x.dense.toNat)).put 5 root).put 6 top

def pending (x : Source) (w : Indices) (top k next : Nat) (s : Bank) :=
  ((x.inputs w 20 top.toUInt64 s).set 11 (reg next)).set 42 (reg (previous x.data k))

def active (x : Source) (w : Indices) (top k next a n h : Nat) (s : Bank) :=
  (((x.pending w top k next s).set 7 (reg (10^h))).set 9 (reg a)).set 10 (reg n)

end Source

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post) (pc : Nat) (b : Bank → Bank) :=
  ∀ s, At p pol q 43 pc m (b s) P

end ViveProofs.Libraries.BTree.Repack
