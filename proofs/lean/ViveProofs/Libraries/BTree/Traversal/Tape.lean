-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Stack

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

structure Tape where
  path : Indices
  used : Nat

def Tape.push (s : Tape) (t : Node v a l h) (r : UInt64) (i : Nat) :=
  Tape.mk ((s.path.write s.used (frameHead t r)).write (s.used+1) (frameKey t r i)) (s.used+2)

structure Region where
  v : Arena
  r : UInt64
  floor : Nat
  cap : Nat

namespace Region

variable (g : Region)

abbrev limit := Traversal.limit g.v g.r
abbrev first := Traversal.first g.r
abbrev rest := Traversal.rest g.r
abbrev at_ := Traversal.at_ g.r
abbrev past := Traversal.past g.r
abbrev space (s : Tape) (height : Nat) := s.used+2*height ≤ g.cap
abbrev Changed (s t : Tape) := Indices.Changed g.floor g.cap s.path t.path

structure Ready (s : Tape) (k : Nat) : Prop where
  fits : s.path.size < UInt64.size
  length : g.cap ≤ s.path.size
  stack : Stack g.v g.r g.floor g.cap s.path.map s.used k

variable {g} {s : Tape}

theorem Ready.height (x : g.Ready s k) : s.used < UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.le_trans x.stack.index.2 x.length) x.fits

theorem Ready.push (t : Node g.v a l h) (links : Links t z) (x : g.Ready s (g.rest l h))
    (room : g.space s z) (pos : i < t.count) :
    g.Ready (s.push t g.r i) (g.at_ (t.rank i)) ∧ g.Changed s (s.push t g.r i) := by
  let d := s.used
  let before := s.path
  let first := before.write d (frameHead t g.r)
  let next := first.write (d+1) (frameKey t g.r i)
  obtain ⟨head,key⟩ := frameFits t g.r pos
  have ht := links.positive t
  have low := x.stack.index.1
  have top : d+1 < g.cap := by unfold space at room; omega
  have here := Nat.lt_of_lt_of_le top x.length
  have older : Stack g.v g.r g.floor g.cap next.map s.used (g.rest l h) := x.stack.agree fun j _ low =>
    (first.kept (by omega)).trans (before.kept (by omega))
  have addr : next.map d = frameHead t g.r :=
    (first.kept (by omega)).trans (before.at_write (by exact Nat.lt_trans (by omega) here) head)
  have spot : next.map (d+1) = frameKey t g.r i :=
    first.at_write (by simp only [first,Indices.size_write]; exact here) key
  have changed : g.Changed s (s.push t g.r i) := by
    apply Indices.Changed.trans (Indices.Changed.write (lo:=g.floor) (hi:=g.cap) (i:=d) (v:=frameHead t g.r) ⟨low,by omega⟩)
    exact Indices.Changed.write ⟨by omega,top⟩
  refine ⟨⟨?_,?_,.frame t links older room addr spot pos⟩,changed⟩
  · rw [changed.size]; exact x.fits
  · rw [changed.size]; exact x.length

end Region

end Traversal

end ViveProofs.Libraries.BTree
