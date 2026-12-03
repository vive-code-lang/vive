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
    (s : Bank) : PC p pol t 15 m (lengths w xs lo mid hi s) (result w xs lo mid hi m) := by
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
  refine At.call g.exchange (g.body.site 15) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  exact done (g.body.site 16) rfl (rotated h.facing (h.facing.cross first.1 (first.2 rfl)) valid edit arranged)

include g h in
private theorem all (cross : Crossed w.order (w.read xs) lo mid hi) (code : UInt64) (s : Bank) :
    PC p pol t 20 m ((lengths w xs lo mid hi s).put 8 code) (result w xs lo mid hi m) := by
  obtain ⟨_,ys,ran,live,edits,values⟩ := Rotate.worker (pol := pol) (m := m) g.rotation h.valid
    h.facing.lower h.facing.upper h.size
  refine At.call g.rotate_ (g.body.site 20) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 6)
    (restore_set (by simp) rfl) ?_
  exact done (g.body.site 21) rfl (rotated h.facing cross live edits values)

include g more cmp h l r

private theorem edges (wide : 2 ≤ mid-lo ∨ 2 ≤ hi-mid) (s : Bank) :
    PC p pol t 17 m (lengths w xs lo mid hi s) (result w xs lo mid hi m) := by
  have top := h.size
  obtain ⟨_,v,ran,post⟩ := cmp.direct pol m xs h.valid (hi-1) lo (by omega) (by omega)
  refine At.compute (g.body.site 17) 11 (word_sub (show 1 ≤ hi by omega)) rfl ?_
  refine At.call g.cmp (g.body.site 18) (·.set 8 (v.map Value.word)) ran rfl (by exact Nat.le_refl 7)
    (restore_set (by simp) rfl) ?_
  cases v with
  | none => exact reject g h.valid post rfl
  | some code =>
    refine At.eq (g.body.site 19) code rfl ?_ ?_
    · intro first
      have lower := Bound.low (up := false) post (.inl first)
      exact At.rebase (all g h (h.facing.cross lower.1 (lower.2 rfl)) code) rfl
    · intro _
      refine At.drop (g.body.site 22) code rfl rfl ?_
      exact At.rebase (pivot g more cmp h wide) rfl

theorem out_of_order (lower : Below w.order true (w.read xs mid) (w.read xs (mid-1))) (s : Bank) :
    PC p pol t 11 m (state w xs lo mid hi s) (result w xs lo mid hi m) := by
  have top := h.size
  have limit := w.sized
  have one : 1 < UInt64.size := by decide
  refine At.compute (g.body.site 11) 9 (word_sub h.facing.lower) rfl ?_
  refine At.compute (g.body.site 12) 10 (word_sub h.facing.upper) rfl ?_
  refine testEq (g.body.site 13) rfl rfl (show mid-lo < UInt64.size by omega) one ?_ ?_
  · intro first
    change mid-lo = 1 at first
    refine testEq (g.body.site 14) rfl rfl (show hi-mid < UInt64.size by omega) one ?_ ?_
    · intro last; change hi-mid = 1 at last; exact pair g h (by omega) (by omega) lower s
    · intro rest; change hi-mid ≠ 1 at rest; exact edges g more cmp h l r (.inr (by omega)) s
  · intro rest; change mid-lo ≠ 1 at rest; exact edges g more cmp h l r (.inl (by omega)) s

end Splice

end ViveProofs.Libraries.Resident.Stable
