-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Index

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Pages
open Resident.Stable (Indices)

def head : List Nat → Nat | [] => 0 | i::_ => i+1

inductive Chain (links : Indices) : List Nat → Prop where
  | nil : Chain links []
  | cons (link : links.map i=head rest) (tail : Chain links rest) : Chain links (i::rest)

/-- Sparse slots below the high water mark belong to one
    resident or to the one-based stack of empty slots. -/
structure SlotsReady (v : Arena) (holes : List Nat) : Prop where
  links : v.cells.size ≤ v.links.size
  capacity : v.top.toNat ≤ v.cells.size
  count : v.top.toNat = v.n+holes.length
  used : ∀ i, i<v.n → v.slot i < v.top.toNat
  unique : holes.Nodup
  empty : ∀ j, j∈holes → j < v.top.toNat ∧ v.cells[j]?.join=none
  free : v.free.toNat=head holes
  chain : Chain v.links holes

theorem SlotsReady.index (slots : SlotsReady v holes) :
    SlotsReady (arena v w width root s) holes :=
  ⟨slots.links,slots.capacity,slots.count,slots.used,slots.unique,slots.empty,slots.free,slots.chain⟩

/-- A zero-capacity tree can retain a zero-initialized node
    allocation after a later request in the same growth failed. -/
structure Blank (v : Arena) : Prop where
  root : v.root=0
  capacity : v.cells.size=0
  top : v.topNode=0
  free : v.freeNode=0
  count : v.nodes.map 20=0
  marker : v.nodes.map 30=0

theorem Blank.length (b : Blank v) : v.n=0 := by have := v.length;have := b.capacity;omega

structure Available (v : Arena) : Prop where
  slots : ∃ holes, SlotsReady v holes
  index : Blank v ∨ ∃ t h s, Stock v t h s

end ViveProofs.Libraries.BTree.Insert
