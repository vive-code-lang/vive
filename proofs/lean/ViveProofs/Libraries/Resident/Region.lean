-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Kernel

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

/-- Subrange of the child. Sizes and positions count residents. -/
structure Region (w : Window) where
  initial : Storage
  base : Nat
  n : Nat
  fits : n + base ≤ w.n

namespace Region

variable {w : Window} (v : Region w)

abbrev pos (i : Nat) := i + v.base
abbrev read (xs : Storage) := shift (w.read xs) v.base
abbrev ready (xs : Storage) := w.Valid xs ∧ Before (w.read xs) (w.read v.initial) v.base

theorem limit : v.pos v.n < UInt64.size := Nat.lt_of_le_of_lt v.fits w.sized
theorem sized : v.n < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_add_right ..) v.limit
theorem bound (h : i ≤ v.n) : v.pos i < UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right h _) v.limit
theorem member (h : i < v.n) : v.pos i < w.n := Nat.lt_of_lt_of_le (Nat.add_lt_add_right h _) v.fits

theorem after (i : Nat) : (v.pos i).toUInt64 + 1 = (v.pos (i+1)).toUInt64 := by
  rw [inc,show v.pos i+1 = v.pos (i+1) by unfold pos; omega]

theorem prior (i : Nat) : (v.pos (i+1)).toUInt64 - 1 = (v.pos i).toUInt64 := by
  rw [show v.pos (i+1) = v.pos i+1 by unfold pos; omega,dec]

theorem distance (i : Nat) : (v.pos i).toUInt64 - (v.pos 0).toUInt64 = i.toUInt64 := by simp [pos]

theorem exchanged (valid : v.ready xs) (live : w.Valid ys)
    (changed : w.read ys = swap (w.read xs) (v.pos i) (v.pos j)) :
    v.ready ys ∧ v.read ys = swap (v.read xs) i j := by
  refine ⟨⟨live,?_⟩,?_⟩
  · rw [changed]
    exact valid.2.swap (Nat.le_add_left ..) (Nat.le_add_left ..)
  · exact (congrArg (shift · v.base) changed).trans (shift_swap ..)

theorem edits (valid : v.ready xs) (performed : Moves v.n (v.read v.initial) (v.read xs)) :
    Edits v.base (v.pos v.n) (w.read v.initial) (w.read xs) :=
  Edits.lift performed fun i h => (valid.2 i h).symm

end Region

end ViveProofs.Libraries.Resident
