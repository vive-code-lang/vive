-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.StructuralKeys.Declared

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

open Resident.Stable (Indices)

/-- A sorted list of bindings, whose actual pairs occupy distinct
    slots. Rank describes logical order independently of node addresses. -/
structure Store where
  projection : StructuralKeys.Plan
  n : Nat
  cells : Array (Option Value)
  slot : Nat → Nat
  key : Sequence Value
  value : Sequence Value
  width : cells.size < UInt64.size
  length : n ≤ cells.size
  unique : ∀ i j, i < n → j < n → slot i = slot j → i = j
  resident : ∀ i, i < n → cells[slot i]? = some (some (.record [key i,value i]))
  complete : ∀ j, cells[j]?.join.isSome → ∃ i, i < n ∧ slot i = j
  valid : ∀ i, i < n → projection.Ready (key i)
  ordered : ∀ i j, i < j → j < n → projection.order.le (key i) (key j) ∧ ¬projection.order.le (key j) (key i)

namespace Store

abbrev order (v : Store) := v.projection.order
def pair (v : Store) (i : Nat) := Value.record [v.key i,v.value i]
def entries (v : Store) := Value.indexed v.n v.cells

theorem fit (v : Store) : v.n < UInt64.size := Nat.lt_of_le_of_lt v.length v.width
theorem inside (v : Store) (h : i < v.n) : v.slot i < v.cells.size := (Array.getElem?_eq_some_iff.mp (v.resident i h)).1
theorem slot_fit (v : Store) (h : i < v.n) : v.slot i < UInt64.size := Nat.lt_trans (v.inside h) v.width

theorem sorted (v : Store) (before : i ≤ j) (low : j < v.n) : v.order.le (v.key i) (v.key j) := by
  by_cases eq : i = j
  · subst i; exact v.order.refl _
  · exact (v.ordered i j (by omega) low).1

def Tied (v : Store) (q : Value) (i : Nat) := v.order.le (v.key i) q ∧ v.order.le q (v.key i)

theorem tied_unique (v : Store) (a : i < v.n) (b : j < v.n) (x : v.Tied q i) (y : v.Tied q j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact ((v.ordered _ _ lt b).2 (v.order.trans y.1 x.2)).elim
  · exact eq
  · exact ((v.ordered _ _ gt a).2 (v.order.trans x.1 y.2)).elim

theorem tag (v : Store) (cmp : Rank v.order (v.key i) q c) : c = 1 ↔ v.Tied q i := by
  unfold Tied
  rw [←cmp.left,←cmp.right]
  rcases cmp.values with rfl | rfl | rfl <;> simp

end Store

structure Arena extends Store where
  nodes : Indices
  links : Indices
  root : Nat
  topNode : UInt64
  freeNode : UInt64
  top : UInt64
  free : UInt64
  words : nodes.size < UInt64.size

namespace Arena

def table (v : Arena) := Value.owner v.nodes.id_ v.nodes.table
def object (v : Arena) := Value.record [v.table,v.entries,.owner v.links.id_ v.links.table,.word v.root.toUInt64,
  .word v.topNode,.word v.freeNode,.word v.top,.word v.free]

abbrev cell (v : Arena) := v.nodes.map

/-- A nonzero word offset containing the sparse address of rank i. -/
structure Points (v : Arena) (at_ i : Nat) : Prop where
  nonzero : 0 < at_
  inside : at_ < v.nodes.size
  rank : i < v.n
  equal : v.cell at_ = v.slot i

theorem Points.fit (pos : Points v a i) : a < UInt64.size := Nat.lt_trans pos.inside v.words

end Arena

end ViveProofs.Libraries.BTree
