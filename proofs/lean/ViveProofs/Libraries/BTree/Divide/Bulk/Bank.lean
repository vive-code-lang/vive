-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Code

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena}

/-- Until the transfer completes, the entries, index and
    free list can describe different stages of the split. -/
structure Fields where
  nodes : Indices
  slots : Value
  links : Indices
  root : Nat
  topNode : UInt64
  freeNode : UInt64
  top : UInt64
  free : UInt64

def old (v : Arena) : Fields := ⟨v.nodes,v.entries,v.links,v.root,v.topNode,v.freeNode,v.top,v.free⟩

def frame (x : Entry.Needle v) (a d : Fields) (s : Bank) : Bank
  | 0 | 1 => none
  | 2 => reg (moving x).n
  | 3 => reg (high x).toNat
  | 4 => reg v.n
  | 5 => reg (staying x).n
  | 33 => d.nodes.slot
  | 34 => some d.slots
  | 35 => d.links.slot
  | 36 => reg d.root
  | 37 => word d.topNode
  | 38 => word d.freeNode
  | 39 => word d.top
  | 40 => word d.free
  | 41 => reg 0
  | 42 => a.nodes.slot
  | 43 => some a.slots
  | 44 => a.links.slot
  | 45 => reg a.root
  | 46 => word a.topNode
  | 47 => word a.freeNode
  | 48 => word a.top
  | 49 => word a.free
  | k => s k

def target_ (nodes links : Indices) (top i : Nat) (cells : Array (Option Value)) : Fields :=
  ⟨nodes,.indexed i cells,links,20,top.toUInt64,0,0,0⟩

def sending (x : Entry.Needle v) (links w l : Indices) (top n : Nat) (src dst : Array (Option Value)) (s : Bank) :=
  let a := {old v with slots:=.indexed (v.n-((moving x).n-n)) src, links:=links}
  let b := frame x a (target_ w l top ((moving x).n-n) dst) s
  ((b.set 11 (reg ((moving x).prev n))).set 14 (reg ((staying x).prev (staying x).n))).set 17 (reg n)

def recycle (x : Entry.Needle v) (dst : Arena) (w l : Indices) (cells : Array (Option Value)) (stop head i : Nat) (s : Bank) :=
  let a := {target_ w l stop (staying x).n cells with top:=v.top,free:=head.toUInt64}
  (frame x a {old dst with top:=0} s).set 29 (reg i)

theorem load (w : Indices) (site : q.code[pc]? = some (.step (.load dst src index) y z))
    (pos : i<w.size) (fit : i<UInt64.size) (val : w.map i=j)
    (held : readWords (packed n s) src=.ok w.table.toSubarray)
    (read : readArg (packed n s) index=.ok i.toUInt64)
    (more : At p pol q n y m (s.set dst (reg j)) P) : At p pol q n pc m s P := by
  subst j
  refine At.write site dst _ ?_ more
  rw [Resident.Stable.loadTable held read pos fit,packed_set]

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 50 pc m (patch s) P

end ViveProofs.Libraries.BTree.Divide.Bulk
