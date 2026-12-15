-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Search
import ViveProofs.Libraries.BTree.Pages.Ascend

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena}

/-- A missing key can still change the page layout. Its whole
    sequence of handles survives. A hit changes just one rank. -/
inductive Result (x : Entry.Needle v) (lo : Nat) (s t : Part) : Option Nat → Prop where
  | miss (absent : x.rank=none) (same : t.slots=s.slots) : Result x lo s t none
  | hit (found : x.rank=some (lo+i)) (gone : Removed s.slots t.slots i k) : Result x lo s t (some k)

def fields (x : Entry.Needle v) (w : Indices) (root free : Nat) (slot : Option Nat) :=
  #[w.slot,ref v.entries,ref x.needle,reg root,reg free,slot.bind reg]

def post (x : Entry.Needle v) (root : Nat) (w : Indices) (a : Part) (h lo free : Nat) (m : Memory) : Post :=
  fun ok ys after => ∃ (u : Indices) (head : Nat) (slot : Option Nat) (t : Part) (fresh : List Nat),
    ok=slot.isSome ∧ ys=fields x u root head slot ∧ after=m ∧ Reduced w u h a t free head fresh ∧ Result x lo a t slot

def pending (x : Entry.Needle v) (root : Nat) (w : Indices) (a free pos : Nat) (s : Bank) : Bank
  | 0 => w.slot
  | 1 => ref v.entries
  | 2 => ref x.needle
  | 3 => reg root
  | 4 => reg free
  | 5 => none
  | 6 => reg a
  | 7 => reg pos
  | 29 => reg 1
  | 30 => reg 0
  | i => s i

def chosen (x : Entry.Needle v) (root : Nat) (w : Indices) (a free pos : Nat) (hit : Option UInt64) (s : Bank) :=
  (pending x root w a free pos s).set 8 (hit.map Value.word)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (pc : Nat) (patch : Bank → Bank) (P : Post) :=
  ∀ s, At p pol q 31 pc m (patch s) P

theorem ascend {x : Entry.Needle v} (d : Prepare.Descent w u a h r s i j f g pages)
    (b : Block w a (h+1) r) (nd : (r.part a).pages.Nodup)
    (sub : post x root u (s.child j) (h+1) (lo+s.start j) g m ok ys after) :
    post x root w (r.part a) (h+2) lo f m ok ys after := by
  obtain ⟨table,free,slot,t,extra,rfl,rfl,rfl,child,answer⟩ := sub
  obtain ⟨z,branch,kept,removed⟩ := d.ascend b nd child
  refine ⟨table,free,slot,z,extra++pages,rfl,rfl,rfl,branch,?_⟩
  cases answer with
  | miss absent same => exact .miss absent (kept same)
  | hit found gone => exact .hit (by rwa [←Nat.add_assoc]) (removed _ _ gone)

end ViveProofs.Libraries.BTree.Pages.Delete
