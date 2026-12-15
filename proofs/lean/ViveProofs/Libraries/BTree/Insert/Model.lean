-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Expansion
import ViveProofs.Libraries.BTree.Pages.Search

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {v : Arena}

/-- The rank and path for an insertion into a non-full leaf. -/
inductive Hole (w : Indices) (node pos : Nat) : Nat → Part → Nat → Prop where
  | leaf (b : Block w node 0 r) (low : pos ≤ r.count) (room : r.count<9) : Hole w node pos 1 (r.part node) pos
  | down {c : Window} (b : Block w a h (c.wrap (.one t))) (child : Hole w node pos h t i) :
      Hole w node pos (h+1) ((c.wrap (.one t)).part a) (c.left.prev.length+i)

inductive Place where
  | resident (slot : Nat)
  | leaf (node pos : Nat)

def Place.value : Place → Value
  | .resident slot => .record [.word 1,.word slot.toUInt64]
  | .leaf a i => .record [.word 0,.word a.toUInt64,.word i.toUInt64]

inductive Located (x : Entry.Needle v) (w : Indices) (h lo : Nat) (t : Part) : Place → Prop where
  | hit (key : x.rank=some i) : Located x w h lo t (.resident (v.slot i))
  | put (miss : x.rank=none) (rank : x.place=lo+i) (hole : Hole w a pos h t i) :
      Located x w h lo t (.leaf a pos)

/-- Descent preserves the root address, never lowers its key
    count and keeps the entire sequence of resident handles. -/
structure Prepared (w u : Indices) (outside : List Nat) (h : Nat) (s t : Part) (free : Supply) : Prop where
  live : Live u h t
  addr : t.addr=s.addr
  count : w.map s.addr ≤ u.map t.addr
  slots : t.slots=s.slots
  growth : Expansion w u outside s.pages t.pages free

theorem Prepared.refl (b : Block w a h r) (pool : Pool w (outside++(r.part a).pages) free) :
    Prepared w w outside (h+1) (r.part a) (r.part a) free :=
  ⟨b.live,rfl,Nat.le_refl _,rfl,.refl pool⟩

theorem Prepared.trans (x : Prepared w u outside h r s free) (y : Prepared u t outside h s z tail) :
    Prepared w t outside h r z tail :=
  ⟨y.live,y.addr.trans x.addr,Nat.le_trans x.count y.count,y.slots.trans x.slots,x.growth.trans y.growth⟩

def fields (v : Arena) (root : Nat) (w : Indices) (s : Supply) :=
  [Value.owner w.id_ w.table,v.entries,.owner v.links.id_ v.links.table,.word root.toUInt64,
    .word s.top.toUInt64,.word s.head.toUInt64,.word v.top,.word v.free]

def answer (x : Entry.Needle v) (root : Nat) (w : Indices) (s : Supply) (pos : Place) :=
  #[some (.record (fields v root w s)),ref x.needle,some pos.value]

def post (x : Entry.Needle v) (root : Nat) (w : Indices) (outside : List Nat) (t : Part) (h lo : Nat) (m : Memory) :
    Post := fun b ys after => ∃ u s pos z, b=true ∧ ys=answer x root u s pos ∧ after=m ∧
      Prepared w u outside h t z s ∧ Located x u h lo z pos

def opened (x : Entry.Needle v) (root : Nat) (w : Indices) (s : Supply) (b : Bank) : Bank
  | 0 => none
  | 1 => ref x.needle
  | 2 => none
  | 3 => w.slot
  | 4 => some v.entries
  | 5 => v.links.slot
  | 6 => reg root
  | 7 => reg s.top
  | 8 => reg s.head
  | 9 => word v.top
  | 10 => word v.free
  | 41 => reg 0
  | i => b i

def focus (x : Entry.Needle v) (root : Nat) (w : Indices) (s : Supply) (a i : Nat) (b : Bank) :=
  ((opened x root w s b).set 20 (reg a)).set 21 (reg i)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (pc : Nat) (patch : Bank → Bank) (P : Post) :=
  ∀ s, At p pol q 45 pc m (patch s) P

end ViveProofs.Libraries.BTree.Insert
