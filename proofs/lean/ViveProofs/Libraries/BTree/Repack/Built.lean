-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Partition
import ViveProofs.Libraries.BTree.Repack.Inventory

namespace ViveProofs.Libraries.BTree.Repack

open Resident.Stable (Indices)

structure Space (w : Indices) (a top n : Nat) : Prop where
  base : 20 ≤ a
  node : a+20 ≤ top
  rest : top+5*credit a n ≤ w.size
  fit : w.size < UInt64.size
  addr : a%20=0
  aligned : top%20=0

/-- The root can be reserved far below its descendants, because
    siblings are allocated together before descending. -/
def area (a top stop i : Nat) := (a ≤ i ∧ i < a+20) ∨ (top ≤ i ∧ i < stop)

structure View (s : Store) (w : Indices) (a top stop : Nat) (v : Arena) : Prop where
  data : v.toStore = s
  size : v.nodes.size = w.size
  same : ∀ j, area a top stop j → v.cell j = w.map j

structure Packed (s : Store) (w : Indices) (a top stop lo n h : Nat) (row : Pages.Row) : Prop where
  length : row.slots.length=n
  keys : Pages.Binds s lo row.slots
  nodes : Inventory row.pages top stop
  branch : h≠0 → 0<row.count
  block : ∀ u, u.size=w.size → (∀ j, area a top stop j → u.map j=w.map j) → Pages.Block u a h row

/-- A completed subtree survives subsequent writes outside its
    root and the interval of descendants it allocated. -/
structure Built (s : Store) (w : Indices) (a top lo n h : Nat) (out : Indices) (stop : Nat) : Prop where
  id_ : out.id_ = w.id_
  size : out.size = w.size
  lower : top ≤ stop
  bound : stop ≤ top+5*credit a n
  aligned : stop%20 = top%20
  outside : ∀ i, ¬area a top stop i → out.map i = w.map i
  filled : a ≠ 20 → 4 ≤ out.map a
  layout : ∃ r, Packed s out a top stop lo n h r

theorem Built.tree (g : Built s w a top lo n h out stop) (v : Arena) (seen : View s out a top stop v) :
    Tree v a lo (lo+n) (h+1) := by
  obtain ⟨r,f⟩ := g.layout
  have b := f.block v.nodes seen.size seen.same
  have pos : h≠0 → 0<v.nodes.map a := by rw [b.hdr.count];exact f.branch
  have keys : Pages.Binds v.toStore lo r.slots := by rw [seen.data];exact f.keys
  have t := Pages.balanced v h (r.part a) lo b.live pos keys
  rw [←f.length]
  exact t

theorem Space.full (x : Space w a t n) : a+20 ≤ w.size := by have := x.node; have := x.rest; omega
theorem Space.limit (x : Space w a t n) : t < UInt64.size := by have := x.rest; have := x.fit; omega

end ViveProofs.Libraries.BTree.Repack
