-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordCopy.Model
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.WordCopy

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code : List Instr :=
  [.step (.len 5 0) 1 1,
   .step (.cmp .le (.reg 3) (.reg 5)) 2 28,
   .step (.bin .sub 4 (.reg 5) (.reg 3)) 3 3,
   .step (.cmp .le (.reg 1) (.reg 4)) 4 28,
   .step (.cmp .le (.reg 2) (.reg 4)) 5 28,
   .step (.cmp .eq (.reg 1) (.reg 2)) 6 7,
   .ret true,
   .step (.cmp .lt (.reg 1) (.reg 2)) 8 18,
   .step (.set 6 (.reg 3)) 9 9,
   .step (.cmp .eq (.reg 6) (.lit 0)) 17 10,
   .step (.cmp .le (.lit 1) (.reg 6)) 11 28,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 12 12,
   .step (.bin .add 7 (.reg 2) (.reg 6)) 13 13,
   .step (.bin .add 9 (.reg 1) (.reg 6)) 14 14,
   .step (.load 8 0 (.reg 9)) 15 28,
   .step (.store 0 (.reg 7) (.reg 8)) 16 28,
   .jump 9,
   .jump 27,
   .step (.set 10 (.lit 0)) 19 19,
   .step (.cmp .lt (.reg 10) (.reg 3)) 20 27,
   .step (.bin .add 11 (.reg 2) (.reg 10)) 21 21,
   .step (.bin .add 13 (.reg 1) (.reg 10)) 22 22,
   .step (.load 12 0 (.reg 13)) 23 28,
   .step (.store 0 (.reg 11) (.reg 12)) 24 28,
   .step (.cmp .le (.reg 10) (.lit 18446744073709551614)) 25 28,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 26 26,
   .jump 19,
   .ret true,
   .ret false]

abbrev Layout (q : CheckedProc) := PLift (Body q code 10)
def inspect (q : CheckedProc) := body? q code 10

structure Input where
  w : Indices
  src : Nat
  dst : Nat
  n : Nat
  width : w.size < UInt64.size
  srcFit : src < UInt64.size
  dstFit : dst < UInt64.size
  fit : n < UInt64.size

namespace Input

def fields (x : Input) (u : Indices) := #[u.slot,reg x.src,reg x.dst,reg x.n]

def bank (x : Input) (u : Indices) (s : Bank) :=
  (((s.set 0 u.slot).set 1 (reg x.src)).set 2 (reg x.dst)).set 3 (reg x.n)

def cursor (x : Input) (u : Indices) (k j : Nat) (s : Bank) := (x.bank u s).set k (reg j)

def post (x : Input) (m : Memory) : Post := fun b ys after =>
  ∃ u, ys = x.fields u ∧ after = m ∧ Outcome x.w x.src x.dst x.n b u

abbrev Runs (x : Input) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 14 pc m (patch s) (x.post m)

end Input

theorem subtract {i j : Nat} (le : j ≤ i) : i.toUInt64 - j.toUInt64 = (i-j).toUInt64 := by
  have eq := add (i-j) j
  rw [Nat.sub_add_cancel le] at eq
  rw [←eq]; simp

end ViveProofs.Libraries.WordCopy
