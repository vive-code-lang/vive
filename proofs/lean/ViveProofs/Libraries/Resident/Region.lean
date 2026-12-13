-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Kernel
import ViveProofs.Libraries.IndexedSort.Mutable

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

def Window.receiver (w : Window) := Mutable.Receiver.slice w.first w.n w.policy

def Window.mutable (w : Window) (m : Memory) : Mutable.Range Value Storage :=
  ⟨w.root,fun _ => m,0,w.n,w.sized,w.order,w.read,w.Valid,w.mayRefuse⟩

theorem Window.access (w : Window) {e : Engine p} (a : e.Accepts w) :
    Mutable.Access (w.mutable m) w.receiver e.compareAt e.swapAt pol := by
  constructor
  · intro q s P xs n pc yes no i j x y d site valid left right passed received pass fail
    exact a.compare site valid left right passed received pass fail
  · intro q s P xs n pc yes no i j x y site valid left right passed received pass fail
    exact e.exchange site valid left right passed received pass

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

def mutable (m : Memory) : Mutable.Range Value Storage :=
  ⟨w.root,fun _ => m,v.base,v.n,v.limit,w.order,v.read,v.ready,w.mayRefuse⟩

theorem access {e : Engine p} (a : e.Accepts w) :
    Mutable.Access (v.mutable m) w.receiver e.compareAt e.swapAt pol := by
  constructor
  · intro q s P xs n pc yes no i j x y d site valid left right passed received pass fail
    exact a.compare site valid.1 (v.member left) (v.member right) passed received pass fail
  · intro q s P xs n pc yes no i j x y site valid left right passed received pass fail
    refine e.exchange site valid.1 (v.member left) (v.member right) passed received ?_
    intro ys live changed
    obtain ⟨ready,edit⟩ := v.exchanged valid live changed
    exact pass ys ready edit

end Region

end ViveProofs.Libraries.Resident
