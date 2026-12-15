-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Splice.Pivot

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Splice

variable {p : Checked} {pol : RunPolicy} {t : Target p} {w : Window} {m : Memory}
  {xs ys : Storage} {lo mid hi a b : Nat} (g : Layout p t)
  (more : Smaller p pol t w m (hi-lo))
  (cmp : Comparisons g w) (h : Ready w xs lo mid hi)
  (l : lo < mid) (r : mid < hi)

private theorem rotated (f : Facing w.order (w.read xs) lo mid hi) (cross : Crossed w.order (w.read xs) lo mid hi)
    (valid : w.Valid ys) (edits : Edits lo hi (w.read xs) (w.read ys))
    (values : w.read ys = w.read xs ∘ rotate lo mid hi) : Completed w xs ys lo hi true :=
  .yes valid (Rotate.motion f.lower f.upper cross values edits) (values ▸ f.crossed cross)

include g h in
private theorem pair (left : mid = lo+1) (right : hi = mid+1) (lower : Below w.order true (w.read xs mid) (w.read xs (mid-1)))
    (s : Bank) : g.atJoin pol 7 m (base w xs lo mid hi s) (result w xs lo mid hi m) := by
  have size := h.size
  have start : mid-1 = lo := by omega
  have last : hi-1 = mid := by omega
  have first : Below w.order true (w.read xs (hi-1)) (w.read xs lo) := by
    rw [last,← start]; exact lower
  obtain ⟨ys,ran,valid,changed⟩ := Exchange.six (pol := pol) (m := m) g.swap_ h.valid (show lo < w.n by omega)
    (show mid < w.n by omega)
  have edit : Edits lo hi (w.read xs) (w.read ys) := by
    rw [changed]; exact .next ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ .same
  have arranged : w.read ys = w.read xs ∘ rotate lo mid hi := by
    rw [Rotate.swap_one left right,changed]; rfl
  refine At.call g.exchange (g.joinBody.site 7) (·.set 0 (w.root ys)) ran rfl
    (restore_set rfl) ?_
  refine At.jump (g.joinBody.site 8) ?_
  exact done (g.joinBody.site 10) rfl (rotated h.facing (h.facing.cross first.1 (first.2 rfl)) valid edit arranged)

include g h in
private theorem all (cross : Crossed w.order (w.read xs) lo mid hi) (code : UInt64) (s : Bank) :
    g.atCrossed pol 5 m ((state w xs lo mid hi s).put 8 code) (result w xs lo mid hi m) := by
  obtain ⟨_,ys,ran,live,edits,values⟩ := Rotate.worker (pol := pol) (m := m) g.rotation h.valid
    h.facing.lower h.facing.upper h.size
  refine At.call g.rotate_ (g.body.site 5) (·.set 0 (w.root ys)) ran rfl
    (restore_set rfl) ?_
  exact done (g.body.site 6) rfl (rotated h.facing cross live edits values)

include g more cmp h l r

private theorem edges (wide : 2 ≤ mid-lo ∨ 2 ≤ hi-mid) (s : Bank) :
    g.atCrossed pol 2 m (state w xs lo mid hi (s.set 8 none)) (result w xs lo mid hi m) := by
  have top := h.size
  obtain ⟨_,v,ran,post⟩ := cmp.direct pol m xs h.valid (hi-1) lo (by omega) (by omega)
  refine At.bin (g.body.site 2) (word_sub (show 1 ≤ hi by omega)) rfl ?_
  refine At.call g.cmp (g.body.site 3) (·.set 8 (v.map Value.word)) ran rfl
    (restore_set rfl) ?_
  cases v with
  | none => exact reject g h.valid post rfl
  | some code =>
    refine At.eq (g.body.site 4) code rfl ?_ ?_
    · intro first
      have lower := Bound.low (up := false) post (.inl first)
      exact At.rebase (all g h (h.facing.cross lower.1 (lower.2 rfl)) code) rfl
    · intro _
      refine At.bin (g.body.site 7) (word_sub h.facing.lower) rfl ?_
      refine At.bin (g.body.site 8) (word_sub h.facing.upper) rfl ?_
      exact At.rebase (pivot g more cmp h wide) rfl

private theorem crossed (wide : 2 ≤ mid-lo ∨ 2 ≤ hi-mid) :
    Produces p pol (Machine.frame g.crossed.proc (args w xs lo mid hi)) m (result w xs lo mid hi m) := by
  refine Produces.start g.body (s := base w xs lo mid hi Bank.empty) (n := 19) ?_ (by
    apply Array.toList_inj.mp
    simp only [args,Array.toList_append,Array.toList_replicate,packed,List.toList_toArray]
    rfl)
  refine At.set (g.body.site 0) 1 rfl ?_
  refine At.set (g.body.site 1) 0 rfl ?_
  exact At.rebase (edges g more cmp h l r wide) rfl

private theorem recurse (wide : 2 ≤ mid-lo ∨ 2 ≤ hi-mid) (s : Bank) :
    g.atJoin pol 9 m (base w xs lo mid hi s) (result w xs lo mid hi m) := by
  obtain ⟨_,ok,_,_,ran,ys,rfl,rfl,post⟩ := crossed g more cmp h l r wide
  refine At.call g.crossed (g.joinBody.site 9) (·.set 0 (w.root ys)) ran rfl (restore_set rfl) ?_
  cases ok <;> exact done (g.joinBody.site _) rfl post

theorem out_of_order (lower : Below w.order true (w.read xs mid) (w.read xs (mid-1))) (s : Bank) :
    g.atJoin pol 3 m (base w xs lo mid hi s) (result w xs lo mid hi m) := by
  have top := h.size
  have limit := w.sized
  have one : 1 < UInt64.size := by decide
  refine At.bin (g.joinBody.site 3) (word_sub h.facing.lower) rfl ?_
  refine testEq (g.joinBody.site 4) rfl rfl (show mid-lo < UInt64.size by omega) one ?_ ?_
  · intro a
    change mid-lo = 1 at a
    refine At.bin (g.joinBody.site 5) (word_sub h.facing.upper) rfl ?_
    refine testEq (g.joinBody.site 6) rfl rfl (show hi-mid < UInt64.size by omega) one ?_ ?_
    · intro b
      change hi-mid = 1 at b
      exact At.rebase (pair g h (by omega) (by omega) lower) rfl
    · intro b
      change hi-mid ≠ 1 at b
      exact At.rebase (recurse g more cmp h l r (by omega)) rfl
  · intro a
    change mid-lo ≠ 1 at a
    exact At.rebase (recurse g more cmp h l r (by omega)) rfl

end Splice

end ViveProofs.Libraries.Resident.Stable
