-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Scan

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {x : Entry.Needle v} {w u : Indices} {r s : Row}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def Loop (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (x : Entry.Needle v) (root h : Nat) :=
  ∀ (w : Indices) (r : Row) (a f lo pos : Nat), Block w a h r → (r.part a).pages.Nodup →
    w.size < UInt64.size → f < UInt64.size → (h≠0 → 0<r.count) →
    Binds v.toStore lo r.slots → Entry.Window x lo (lo+r.slots.length) →
    Runs p pol q m 4 (pending x root w a f pos) (post x root w (r.part a) (h+1) lo f m)

theorem descend (next : Loop p pol q m x root h) (b : Block w a (h+1) r) (nd : (r.part a).pages.Nodup)
    (width : w.size < UInt64.size) (fit : f < UInt64.size) (binds : Binds v.toStore lo r.slots)
    (d : Prepare.Descent w u a h r s i j f head fresh)
    (window : Entry.Window x (lo+s.start j) (lo+s.stop j)) :
    Runs p pol q m 4 (pending x root u (s.child j).addr head i) (post x root w (r.part a) (h+2) lo f m) := by
  let child := s.child j
  obtain ⟨t,eq,hdr⟩ := (d.block.kids j d.link).1.unpack
  have unique := Row.uniqueChild s (d.custody.unique nd) d.link
  have size : u.size < UInt64.size := d.custody.edit.size ▸ width
  have order : Binds v.toStore lo s.slots := d.order ▸ binds
  have same : t.slots=child.slots := congrArg Part.slots eq.symm
  have range : Entry.Window x (lo+s.start j) (lo+s.start j+t.slots.length) := by
    rw [same,Nat.add_assoc];exact window
  have live : 0 < t.count := by have := d.ready;have := hdr.hdr.count;omega
  have step := next u t child.addr head _ i hdr (eq ▸ unique) size (d.custody.free_.fit fit size)
    (fun _ => live) (same ▸ order.child d.link) range
  rw [←eq] at step
  intro frame
  exact (step frame).weaken (fun _ _ _ out => ascend d b nd out)

theorem prepare (g : Layout p q v.projection) (next : Loop p pol q m x root h)
    (b : Block w a (h+1) r) (nd : (r.part a).pages.Nodup) (width : w.size < UInt64.size)
    (fit : f < UInt64.size) (order : Binds v.toStore lo r.slots) (low : i ≤ r.count) (live : 0 < r.count)
    (window : Entry.Window x (lo+r.start i) (lo+r.stop i)) :
    Runs p pol q m 11 (chosen x root w a f i none) (post x root w (r.part a) (h+2) lo f m) := by
  obtain ⟨_,_,_,mem,ran,u,s,j,head,fresh,rfl,rfl,same,d⟩ :=
    Prepare.worker (pol:=pol) (m:=m) g.prepare b nd width fit low live
  subst mem
  let child := s.child j
  have below : Entry.Window x (lo+s.start j) (lo+s.stop j) :=
    Search.expand window (Nat.add_le_add_left d.lower _) (Nat.add_le_add_left d.upper _)
  have more := descend next b nd width fit order d below
  intro frame
  refine At.clear (g.body.site 11) 11 rfl ?_
  let edit (s : Bank) := ((s.set 0 u.slot).set 4 (reg head)).set 11 (reg child.addr)
  refine At.call g.links.prepare (g.body.site 12) edit ran rfl (restore_three rfl) ?_
  refine At.write (g.body.site 13) 6 child.addr.toUInt64 rfl ?_
  refine At.jump (g.body.site 14) ?_
  exact At.rebase more rfl

end ViveProofs.Libraries.BTree.Pages.Delete
