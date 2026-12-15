-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Code

namespace ViveProofs.Libraries.BTree.Pages.Prepare

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {x : Site} {w : Indices} {back : Bool}

theorem borrow (g : Layout p q) (s : Neighbors w x c h l k r) (width : w.size < UInt64.size)
    (four : w.map (Lend.child x back)=4) (live : 4 < Lend.count x back w) :
    Runs p pol q m (if back then 12 else 25) (peer x w back free)
      (post w x.parent h (c.wrap (x.pair l k r)) (Lend.pos x back) free m) := by
  have room := s.room width
  intro frame
  cases back with
  | true =>
    change 4 < w.map x.left at live
    have size : w.map x.left ≤ 9 := s.left.hdr.count ▸ s.left.hdr.bound
    obtain ⟨_,_,_,_,ran,u,rfl,rfl,rfl,a⟩ := Lend.left (pol:=pol) (m:=m) g.l room (by omega) size
    refine At.call g.left (g.body.site 12) (fun v => v.set 0 u.slot) ran rfl (restore_set rfl) ?_
    refine At.write (g.body.site 13) 4 x.right.toUInt64 rfl ?_
    exact At.finish (g.body.site 14) (fields u x.parent (x.pos+1) free x.right) rfl (borrowed s width four live a)
  | false =>
    change 4 < w.map x.right at live
    have size : w.map x.right ≤ 9 := s.right.hdr.count ▸ s.right.hdr.bound
    obtain ⟨_,_,_,_,ran,u,rfl,rfl,rfl,a⟩ := Lend.right (pol:=pol) (m:=m) g.r room (by omega) size
    refine At.call g.right (g.body.site 25) (fun v => v.set 0 u.slot) ran rfl (restore_set rfl) ?_
    refine At.jump (g.body.site 26) ?_
    refine At.write (g.body.site 28) 4 x.left.toUInt64 rfl ?_
    exact At.finish (g.body.site 29) (fields u x.parent x.pos free x.left) rfl (borrowed s width four live a)

theorem combine (g : Layout p q) (s : Neighbors w x c h l k r) (width : w.size < UInt64.size)
    (fit : free < UInt64.size) (a : l.count=4) (b : r.count=4) :
    Runs p pol q m (if back then 17 else 27) (peer x w back free)
      (post w x.parent h (c.wrap (x.pair l k r)) (Lend.pos x back) free m) := by
  obtain ⟨_,_,_,_,ran,u,rfl,rfl,rfl,done⟩ := Merge.merge (pol:=pol) (m:=m) g.m s width fit a b
  let edit (v : Bank) := (v.set 0 u.slot).set 3 (reg x.right)
  intro frame
  cases back with
  | true =>
    have previous : (x.pos+1).toUInt64 - 1 = x.pos.toUInt64 := by
      have h := IndexedSort.subtract (show 1 ≤ x.pos+1 by omega)
      rw [Nat.add_sub_cancel] at h
      exact h
    refine At.bin (g.body.site 17) previous rfl ?_
    refine At.call g.merge (g.body.site 18) edit ran rfl (restore_pair rfl) ?_
    refine At.write (g.body.site 19) 4 x.left.toUInt64 rfl ?_
    exact At.finish (g.body.site 20) (fields u x.parent (x.pos+1) x.right x.left) rfl (merged (back:=true) s done a b)
  | false =>
    refine At.call g.merge (g.body.site 27) edit ran rfl (restore_pair rfl) ?_
    refine At.write (g.body.site 28) 4 x.left.toUInt64 rfl ?_
    exact At.finish (g.body.site 29) (fields u x.parent x.pos x.right x.left) rfl (merged (back:=false) s done a b)

end ViveProofs.Libraries.BTree.Pages.Prepare
