-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Edit

namespace ViveProofs.Libraries.BTree.Pages.Split

open Resident.Stable (Indices)
variable {w v t : Indices} {x : Site} {a b : Row}

/-- Internal pages copy all five right edges. A leaf retains
    the zero marker installed on the new page. -/
theorem halves (h : Room w x) (cp : sliced x w v) (gap : shifted x w v t)
    (src : Block w x.left n (a.join k b)) (lc : a.count=4) (rc : b.count=4) :
    let u := finish x w t
    (Header u x.left n a.count ∧ Read u x.left n a) ∧
    (Header u x.right n b.count ∧ Read u x.right n b) := by
  let q := promote x w t
  let u := finish x w t
  obtain ⟨init,_,marker⟩ := New.reset h.right
  have e := copyEdit h cp
  have f := (shiftEdit h e.toSame gap).trans (promoteEdit h (both h cp gap).toSame)
  have changed := footprint h ⟨v,t,cp,gap,rfl⟩
  have aware := init.kept x.left h.left (by simp [h.lr])
  have before := e.kept x.left h.left (by simp [h.lr])
  have low := f.kept x.left (h.left.moved e.toSame) (by simp [Ne.symm h.pl])
  have high := f.kept x.right (h.right.moved e.toSame) (by simp [Ne.symm h.pr])
  have lr := h.left.apart h.right h.lr
  have pl := h.root.apart h.left h.pl
  have pr := h.root.apart h.right h.pr
  unfold Apart at lr pl pr
  have room : q.size=w.size := f.size.trans e.size
  have := h.left.size
  have := h.right.size
  have kept (i : Nat) (p : x.parent≠i) (l : x.left≠i) (r : x.right≠i) : u.map i = q.map i :=
    (((q.write x.left 4).write x.right 4).kept p).trans (((q.write x.left 4).kept r).trans (q.kept l))
  have left (i : Nat) (start : x.left<i) (stop : i<x.left+20) : u.map i = w.map i :=
    (kept _ (by omega) (by omega) (by omega)).trans ((low i (by omega) stop).trans (before i (by omega) stop))
  have right (i : Nat) (start : x.right<i) (stop : i<x.right+20) : u.map i = v.map i :=
    (kept _ (by omega) (by omega) (by omega)).trans (high i (by omega) stop)
  have lh : u.map x.left=4 :=
    (((q.write x.left 4).write x.right 4).kept h.pl).trans
      (((q.write x.left 4).kept (Ne.symm h.lr)).trans (q.at_write (by omega) (by decide)))
  have rh : u.map x.right=4 :=
    (((q.write x.left 4).write x.right 4).kept h.pr).trans
      ((q.write x.left 4).at_write (by rw [Indices.size_write];omega) (by decide))
  have lh' : Header u x.left n a.count :=
    ⟨h.left.moved changed.toSame,by omega,lh.trans lc.symm,fun zero => (left _ (by omega) (by omega)).trans (src.hdr.marker zero)⟩
  have rh' : Header u x.right n b.count := by
    refine ⟨h.right.moved changed.toSame,by omega,rh.trans rc.symm,fun zero => ?_⟩
    rw [right _ (by omega) (by omega),Moved.kept cp (by omega) (by rw [if_pos (src.hdr.marker zero)];omega),marker]
  have prev := src.read.after
  rw [lc] at prev
  refine ⟨⟨lh',src.read.before.moved (fun i hi => left _ (by omega) (by omega))
    (fun i hi _ => left _ (by omega) (by omega))⟩,rh',prev.moved ?_ ?_⟩
  · intro i hi
    rw [right _ (by omega) (by omega),Moved.key cp (by omega) (by decide),aware _ (by omega) (by omega)]
  intro i hi on
  rw [right _ (by omega) (by omega),Moved.edge cp (by rw [if_neg (src.edge on)];omega) (by omega),
    aware _ (by omega) (by omega)]

end ViveProofs.Libraries.BTree.Pages.Split
