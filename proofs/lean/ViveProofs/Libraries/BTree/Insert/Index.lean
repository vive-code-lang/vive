-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Model

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {v : Arena} {w : Indices} {t : Part} {s : Supply}

def arena (v : Arena) (w : Indices) (width : w.size < UInt64.size) (root : Nat) (s : Supply) : Arena :=
  {v with nodes:=w,words:=width,root:=root,topNode:=s.top.toUInt64,freeNode:=s.head.toUInt64}

structure Stock (v : Arena) (t : Part) (h : Nat) (s : Supply) : Prop extends Placed v t h where
  pool : Pool v.nodes t.pages s
  reserved : 20*(v.cells.size/4+3) ≤ v.nodes.size
  top : v.topNode=s.top.toUInt64
  free : v.freeNode=s.head.toUInt64

structure Completed (w u : Indices) (old now : Part) (h d : Nat) (free : Supply) : Prop where
  root : Root u now d
  depth : d=h ∨ d=h+1
  order : now.slots=old.slots
  edit : Expansion w u [] old.pages now.pages free

theorem Completed.stock (done : Completed v.nodes w t z h d free) (orig : Stock v t h s) :
    Stock (arena v w done.edit.pool.width z.addr free) z d free := by
  refine ⟨⟨done.root,rfl,?_,?_⟩,done.edit.pool,?_,rfl,rfl⟩
  · rw [done.order];exact orig.length
  · rw [done.order];exact orig.keys
  exact done.edit.edit.size ▸ orig.reserved

def result (x : Entry.Needle v) (w : Indices) (t : Part) (h : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ u z d free pos, b=true ∧ ys=answer x z.addr u free pos ∧ after=m ∧
    Completed w u t z h d free ∧ Located x u (d+1) 0 z pos

end ViveProofs.Libraries.BTree.Insert
