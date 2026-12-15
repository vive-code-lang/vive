-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Extreme.Select

namespace ViveProofs.Libraries.BTree.Pages.Extreme

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

private theorem walk (g : Layout p q) (root : Nat) (last : Bool) (h : Nat) :
    ∀ (w : Indices) (r : Row) (a f : Nat), Block w a h r → (r.part a).pages.Nodup →
      w.size < UInt64.size → f < UInt64.size → 0 < w.map a →
      Runs p pol q m 1 (state w root last f a) (post root last w (r.part a) (h+1) f m) := by
  induction h with
  | zero =>
    intro w r a f b _ width _ live
    exact enter g b width (fun _ => leaf g b width live) (fun ne => (ne rfl).elim)
  | succ h ih =>
    intro w r a f b nd width fit live
    refine enter g b width (by omega) ?_
    intro _ frame
    have low : pos last r ≤ r.count := by unfold pos;split <;> omega
    obtain ⟨_,_,_,out,ran,u,s,j,head,fresh,rfl,rfl,same,d⟩ :=
      Prepare.worker (pol:=pol) (m:=m) g.branch b nd width fit low (b.hdr.count ▸ live)
    subst out
    let child := s.child j
    obtain ⟨t,eq,hdr⟩ := (d.block.kids j d.link).1.unpack
    have unique := Row.uniqueChild s (d.custody.unique nd) d.link
    have size : u.size < UInt64.size := d.custody.edit.size ▸ width
    have next : Runs p pol q m 1 (state u root last head child.addr) (post root last u child (h+1) head m) := by
      have step := ih u t child.addr head hdr (eq ▸ unique) size (d.custody.free_.fit fit size)
        (show 0 < u.map child.addr from Nat.lt_of_lt_of_le (by decide) d.ready)
      rw [←eq] at step
      exact step
    refine At.clear (g.body.site 11) 12 rfl ?_
    let edit (s : Bank) := ((s.set 0 u.slot).set 3 (reg head)).set 12 (reg child.addr)
    refine At.call g.prepare (g.body.site 12) edit ran rfl (restore_three rfl) ?_
    refine At.write (g.body.site 13) 5 child.addr.toUInt64 rfl ?_
    refine At.jump (g.body.site 14) ?_
    refine At.weaken (At.rebase next rfl) ?_
    exact fun _ _ _ out => ascend d b nd out

/-- The whole checked traversal removes the first or last
    handle. The root stays at its address until shrink_root. -/
theorem worker (g : Layout p q) (last : Bool) (t : Live w (h+1) x) (unique : x.pages.Nodup)
    (width : w.size < UInt64.size) (fit : f < UInt64.size) (live : 0 < w.map x.addr) :
    Produces p pol (Machine.frame q (args w x.addr last f)) m (post x.addr last w x (h+1) f m) := by
  obtain ⟨r,eq,b⟩ := t.unpack
  have main := walk (pol:=pol) (m:=m) g x.addr last h w r x.addr f b (eq ▸ unique) width fit live
  rw [←eq] at main
  let base := Prepare.bank w x.addr last.toNat f Bank.empty
  refine Produces.start g.body (n:=13) (s:=base) ?_ rfl
  refine At.write (g.body.site 0) 5 x.addr.toUInt64 rfl ?_
  exact main Bank.empty

end ViveProofs.Libraries.BTree.Pages.Extreme
